/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.ObservableConcentration
import LeanMachineLearning.SpinGlasses.Talagrand.BeyondATLine.GaussianTiltedFreeEnergy
import LeanMachineLearning.ForMathlib.Probability.Gibbs.FiniteGibbsMeasure
import LeanMachineLearning.SpinGlasses.Talagrand.DecoupledSystems.SKFirstMoment
import LeanMachineLearning.SpinGlasses.Talagrand.GaussianFluctuation.SKGaussianFluctuation
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Energy
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpTilt
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.MeanLeTail
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogSumExp
import Mathlib.Algebra.Order.Star.Real

/-!
# The coupled free energy (Talagrand, Eqs. (1.283)--(1.286))

Two copies of a system with energy `f` that interact through `λ Θ(σ¹, σ²)` have partition function
`Z_λ = ∑_{σ¹,σ²} exp(f σ¹ + f σ² + λ Θ(σ¹, σ²))`.  Since `Z_0 = (∑_σ exp (f σ))²`, one has
`log Z_λ - log Z_0 = log ⟨exp(λ Θ)⟩`, the average being over two independent replicas of the
Gibbs measure of `f`.  For `Θ = R₁₂ · M` this is the identity (1.286).

## References

* M. Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Eqs. (1.283)--(1.286).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix

namespace SpinGlasses

/-- **Eq. (1.286), finite form.**  For a finite nonempty configuration space `α`, an energy
`f` and a pair interaction `Θ`,
`log ∑_{x,y} exp(f x + f y + Θ x y) - log ∑_{x,y} exp(f x + f y)
  = log 𝔼_{σ¹,σ² ∼ Gibbs(f)} exp(Θ(σ¹, σ²))`. -/
theorem log_sum_sum_exp_coupled_sub {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (f : α → ℝ) (Θ : α → α → ℝ) :
    Real.log (∑ x, ∑ y, Real.exp (f x + f y + Θ x y)) -
        Real.log (∑ x, ∑ y, Real.exp (f x + f y)) =
      Real.log (∫ σ : Fin 2 → α, Real.exp (Θ (σ 0) (σ 1))
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted f)) := by
  have hZ : 0 < ∑ b, Real.exp (f b) := Finset.sum_pos (fun b _ => Real.exp_pos _)
    Finset.univ_nonempty
  have hA : 0 < ∑ x, ∑ y, Real.exp (f x + f y + Θ x y) :=
    Finset.sum_pos (fun x _ => Finset.sum_pos (fun y _ => Real.exp_pos _) Finset.univ_nonempty)
      Finset.univ_nonempty
  have hZ2 : ∑ x, ∑ y, Real.exp (f x + f y) = (∑ b, Real.exp (f b)) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
    simp only [Real.exp_add]
  have hint : ∫ σ : Fin 2 → α, Real.exp (Θ (σ 0) (σ 1))
      ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted f) =
      (∑ x, ∑ y, Real.exp (f x + f y + Θ x y)) / (∑ b, Real.exp (f b)) ^ 2 := by
    rw [integral_pi_fin_two_count_tilted f (fun x y => Real.exp (Θ x y)), Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Real.exp_add]
    field_simp
  rw [hint, hZ2, Real.log_div hA.ne' (pow_pos hZ 2).ne']

/-- **The Gibbs mass of a set of pairs is a two-replica probability.**  For the energy `f x + f y`
of two independent copies, the Gibbs mass of `{(x, y) : C x y}` is the probability, for two
independent replicas of the Gibbs measure of `f`, that `C (σ 0) (σ 1)` holds. -/
theorem sum_filter_exp_pair_div {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (f : α → ℝ) (C : α → α → Prop) [∀ x y, Decidable (C x y)] :
    (∑ y ∈ Finset.univ.filter (fun y : α × α => C y.1 y.2), Real.exp (f y.1 + f y.2)) /
        ∑ y : α × α, Real.exp (f y.1 + f y.2) =
      ∫ σ : Fin 2 → α, (if C (σ 0) (σ 1) then (1 : ℝ) else 0)
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted f) := by
  rw [integral_pi_fin_two_count_tilted f (fun x y => if C x y then (1 : ℝ) else 0),
    Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_div]
  have hZ2 : ∑ y : α × α, Real.exp (f y.1 + f y.2) = (∑ b, Real.exp (f b)) ^ 2 := by
    rw [Fintype.sum_prod_type, sq, Finset.sum_mul_sum]
    simp only [Real.exp_add]
  rw [hZ2]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hC : C x y
  · simp only [hC, ↓reduceIte, mul_one, Real.exp_add]
    field_simp
  · simp [hC]

section SK

/-- **The coupled partition function** `Z_{N,λ}` of two SK systems with the same disorder `g`
that interact through `λ N R₁,₂ = λ ∑ᵢ σ¹ᵢ σ²ᵢ` (Talagrand, Eqs. (1.283), (1.284)); here `M`
is the number of spins. -/
noncomputable def skCoupledPartition (M : ℕ) (β h lam : ℝ) (g : FinPairs M → ℝ) : ℝ :=
  ∑ σ : Fin M → ℤˣ, ∑ τ : Fin M → ℤˣ, Real.exp (skGibbsEnergy M β h g σ +
    skGibbsEnergy M β h g τ + lam * ∑ i, ((σ i : ℤ) : ℝ) * ((τ i : ℤ) : ℝ))

/-- The defining formula of `skCoupledPartition`, for rewriting. -/
theorem skCoupledPartition_def (M : ℕ) (β h lam : ℝ) (g : FinPairs M → ℝ) :
    skCoupledPartition M β h lam g =
      ∑ σ : Fin M → ℤˣ, ∑ τ : Fin M → ℤˣ, Real.exp (skGibbsEnergy M β h g σ +
      skGibbsEnergy M β h g τ + lam * ∑ i, ((σ i : ℤ) : ℝ) * ((τ i : ℤ) : ℝ)) := rfl

/-- **The coupled free energy** `ψ_M(λ) = M⁻¹ 𝔼 log Z_{M,λ} - M⁻¹ 𝔼 log Z_{M,0}`
(Talagrand, Eq. (1.285)). -/
noncomputable def skCoupledFreeEnergy (M : ℕ) (β h lam : ℝ) : ℝ :=
  (M : ℝ)⁻¹ * ((∫ g, Real.log (skCoupledPartition M β h lam g)
      ∂(Measure.pi fun _ : FinPairs M => gaussianReal 0 1)) -
    ∫ g, Real.log (skCoupledPartition M β h 0 g)
      ∂(Measure.pi fun _ : FinPairs M => gaussianReal 0 1))

/-- The defining formula of `skCoupledFreeEnergy`, for rewriting. -/
theorem skCoupledFreeEnergy_def (M : ℕ) (β h lam : ℝ) :
    skCoupledFreeEnergy M β h lam =
      (M : ℝ)⁻¹ * ((∫ g, Real.log (skCoupledPartition M β h lam g)
        ∂(Measure.pi fun _ : FinPairs M => gaussianReal 0 1)) -
      ∫ g, Real.log (skCoupledPartition M β h 0 g)
        ∂(Measure.pi fun _ : FinPairs M => gaussianReal 0 1)) := rfl

/-- **The mean overlap of the coupled system** `𝔼 ⟨R₁,₂⟩_λ`, where `⟨·⟩_λ` is the Gibbs average
for the Hamiltonian (1.283), `R₁,₂ = M⁻¹ ∑ᵢ σ¹ᵢ σ²ᵢ`; this is `ψ_M'(λ)`
(`hasDerivAt_skCoupledFreeEnergy`). -/
noncomputable def skCoupledOverlapMean (M : ℕ) (β h lam : ℝ) : ℝ :=
  (M : ℝ)⁻¹ * ∫ g, (∑ σ : Fin M → ℤˣ, ∑ τ : Fin M → ℤˣ,
    (∑ i, ((σ i : ℤ) : ℝ) * ((τ i : ℤ) : ℝ)) * Real.exp (skGibbsEnergy M β h g σ +
      skGibbsEnergy M β h g τ + lam * ∑ i, ((σ i : ℤ) : ℝ) * ((τ i : ℤ) : ℝ))) /
    skCoupledPartition M β h lam g ∂(Measure.pi fun _ : FinPairs M => gaussianReal 0 1)

/-- The defining formula of `skCoupledOverlapMean`, for rewriting. -/
theorem skCoupledOverlapMean_def (M : ℕ) (β h lam : ℝ) :
    skCoupledOverlapMean M β h lam =
      (M : ℝ)⁻¹ * ∫ g, (∑ σ : Fin M → ℤˣ, ∑ τ : Fin M → ℤˣ,
      (∑ i, ((σ i : ℤ) : ℝ) * ((τ i : ℤ) : ℝ)) * Real.exp (skGibbsEnergy M β h g σ +
        skGibbsEnergy M β h g τ + lam * ∑ i, ((σ i : ℤ) : ℝ) * ((τ i : ℤ) : ℝ))) /
      skCoupledPartition M β h lam g ∂(Measure.pi fun _ : FinPairs M => gaussianReal 0 1) := rfl

/-- **The two-replica system as a Gaussian field on pairs of configurations.**  There are
coefficient vectors `a`, offsets `d` and the overlap numerator `b` on the pairs `(σ, τ)` such that
the energy of the pair is the linear form `a (σ, τ) ⬝ᵥ g + d (σ, τ)` of the disorder, with
variance `a ⬝ᵥ a ≤ 2 β² M`. -/
theorem exists_sk_coupled_data (M : ℕ) (β h : ℝ) :
    ∃ (a : (Fin M → ℤˣ) × (Fin M → ℤˣ) → FinPairs M → ℝ)
      (d b : (Fin M → ℤˣ) × (Fin M → ℤˣ) → ℝ),
      (∀ x g, skGibbsEnergy M β h g x.1 + skGibbsEnergy M β h g x.2 = a x ⬝ᵥ g + d x) ∧
      (∀ x, b x = ∑ i, ((x.1 i : ℤ) : ℝ) * ((x.2 i : ℤ) : ℝ)) ∧
      (∀ x, |b x| ≤ M) ∧ ∀ x, a x ⬝ᵥ a x ≤ 2 * β ^ 2 * M := by
  obtain ⟨a, ha, hv⟩ := exists_sk_linear_data M β h
  refine ⟨fun x => a x.1 + a x.2, fun x => h * (∑ i, ((x.1 i : ℤ) : ℝ) + ∑ i, ((x.2 i : ℤ) : ℝ)),
    fun x => ∑ i, ((x.1 i : ℤ) : ℝ) * ((x.2 i : ℤ) : ℝ), fun x g => ?_, fun x => rfl,
    fun x => ?_, fun x => ?_⟩
  · rw [ha, ha, add_dotProduct]
    ring
  · refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    simp only [abs_mul, abs_unit_intCast, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  · have h1 := hv x.1
    have h2 := hv x.2
    have h3 : 0 ≤ (a x.1 - a x.2) ⬝ᵥ (a x.1 - a x.2) := dotProduct_self_star_nonneg _
    simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub,
      dotProduct_comm (a x.2) (a x.1)] at h3 ⊢
    nlinarith

/-- The coupled partition function is the partition function of the Gaussian field `a x ⬝ᵥ g`
on pairs of configurations, tilted by `λ b`. -/
theorem skCoupledPartition_eq {M : ℕ} {β h : ℝ}
    {a : (Fin M → ℤˣ) × (Fin M → ℤˣ) → FinPairs M → ℝ} {d b : (Fin M → ℤˣ) × (Fin M → ℤˣ) → ℝ}
    (hE : ∀ x g, skGibbsEnergy M β h g x.1 + skGibbsEnergy M β h g x.2 = a x ⬝ᵥ g + d x)
    (hb : ∀ x, b x = ∑ i, ((x.1 i : ℤ) : ℝ) * ((x.2 i : ℤ) : ℝ)) (lam : ℝ)
    (g : FinPairs M → ℝ) :
    skCoupledPartition M β h lam g = ∑ x, Real.exp (a x ⬝ᵥ g + d x + lam * b x) := by
  simp only [skCoupledPartition_def]
  rw [← Finset.sum_product']
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hE x g, hb x]

/-- The coupled log-partition function is integrable for every deterministic coupling. -/
theorem integrable_log_skCoupledPartition (M : ℕ) (β h lam : ℝ) :
    Integrable (fun g => Real.log (skCoupledPartition M β h lam g))
      (Measure.pi fun _ : FinPairs M => gaussianReal 0 1) := by
  obtain ⟨a, d, b, hE, hb, -, -⟩ := exists_sk_coupled_data M β h
  simp_rw [skCoupledPartition_eq hE hb]
  simpa only [add_assoc] using
    integrable_log_sum_exp_linear_gaussian a (fun x => d x + lam * b x)

/-- At zero coupling the two partition functions multiply at each fixed disorder. -/
theorem skCoupledPartition_zero_coupling (M : ℕ) (β h : ℝ) (g : FinPairs M → ℝ) :
    skCoupledPartition M β h 0 g =
      (∑ σ : Fin M → ℤˣ, Real.exp (skGibbsEnergy M β h g σ)) ^ 2 := by
  simp only [skCoupledPartition, zero_mul, add_zero, Real.exp_add, ← Finset.mul_sum,
    ← Finset.sum_mul, pow_two]

/-- `ψ_M(0) = 0`. -/
theorem skCoupledFreeEnergy_zero (M : ℕ) (β h : ℝ) : skCoupledFreeEnergy M β h 0 = 0 := by
  simp [skCoupledFreeEnergy]

/-- **Derivative of the coupled free energy** (Talagrand, after (1.286)):
`ψ_M'(λ) = 𝔼 ⟨R₁,₂⟩_λ`. -/
theorem hasDerivAt_skCoupledFreeEnergy (M : ℕ) (β h t : ℝ) :
    HasDerivAt (skCoupledFreeEnergy M β h) (skCoupledOverlapMean M β h t) t := by
  obtain ⟨a, d, b, hE, hb, -, -⟩ := exists_sk_coupled_data M β h
  have hΨ := (hasDerivAt_integral_log_sum_exp_add_mul_random
    (P := Measure.pi fun _ : FinPairs M => gaussianReal 0 1) (X := fun g x => a x ⬝ᵥ g + d x)
    (b := fun _ => b) (fun x => by fun_prop) (fun x => integrable_const _)
    (integrable_log_sum_exp_linear_gaussian a d) t).2
  simp only [integral_count_tilted_smul, smul_eq_mul] at hΨ
  have hfun : skCoupledFreeEnergy M β h = fun s => (M : ℝ)⁻¹ * ((∫ g : FinPairs M → ℝ,
      Real.log (∑ x, Real.exp (a x ⬝ᵥ g + d x + s * b x))
        ∂(Measure.pi fun _ : FinPairs M => gaussianReal 0 1)) -
      ∫ g : FinPairs M → ℝ, Real.log (∑ x, Real.exp (a x ⬝ᵥ g + d x + 0 * b x))
        ∂(Measure.pi fun _ : FinPairs M => gaussianReal 0 1)) := by
    funext s
    simp only [skCoupledFreeEnergy, skCoupledPartition_eq hE hb]
  rw [hfun]
  refine ((hΨ.sub_const _).const_mul (M : ℝ)⁻¹).congr_deriv ?_
  simp only [skCoupledOverlapMean_def]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  simp only [skCoupledPartition_eq hE hb, Finset.sum_div]
  rw [← Finset.sum_product']
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hE x g, hb x]
  rw [← hb x]
  ring

/-- **Convexity of the coupled free energy** (Hölder's inequality, after (1.286)). -/
theorem convexOn_skCoupledFreeEnergy (M : ℕ) (β h : ℝ) :
    ConvexOn ℝ Set.univ (skCoupledFreeEnergy M β h) := by
  obtain ⟨a, d, b, hE, hb, -, -⟩ := exists_sk_coupled_data M β h
  have hc := convexOn_integral_log_sum_exp_add_mul
    (P := Measure.pi fun _ : FinPairs M => gaussianReal 0 1) (X := fun g x => a x ⬝ᵥ g + d x)
    (b := fun _ => b) (fun x => by fun_prop) (fun x => integrable_const _)
    (integrable_log_sum_exp_linear_gaussian a d)
  have hfun : skCoupledFreeEnergy M β h = fun s => (M : ℝ)⁻¹ * ((∫ g : FinPairs M → ℝ,
      Real.log (∑ x, Real.exp (a x ⬝ᵥ g + d x + s * b x))
        ∂(Measure.pi fun _ : FinPairs M => gaussianReal 0 1)) -
      ∫ g : FinPairs M → ℝ, Real.log (∑ x, Real.exp (a x ⬝ᵥ g + d x + 0 * b x))
        ∂(Measure.pi fun _ : FinPairs M => gaussianReal 0 1)) := by
    funext s
    simp only [skCoupledFreeEnergy, skCoupledPartition_eq hE hb]
  rw [hfun]
  simpa only [smul_eq_mul, sub_eq_add_neg, Pi.add_apply] using
    ConvexOn.smul (c := (M : ℝ)⁻¹) (inv_nonneg.2 (Nat.cast_nonneg M))
      (hc.add_const (-(∫ g : FinPairs M → ℝ,
        Real.log (∑ x, Real.exp (a x ⬝ᵥ g + d x + 0 * b x))
          ∂(Measure.pi fun _ : FinPairs M => gaussianReal 0 1))))

/-- The coupled partition function is positive. -/
theorem skCoupledPartition_pos (M : ℕ) (β h lam : ℝ) (g : FinPairs M → ℝ) :
    0 < skCoupledPartition M β h lam g :=
  Finset.sum_pos (fun _ _ => Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)
    Finset.univ_nonempty

/-- **`𝔼 ⟨R₁,₂⟩ ≥ 0`.**  At `λ = 0` the numerator of the Gibbs average of the overlap is
`∑ᵢ (∑_σ σᵢ e^{-H(σ)})²`, since the two replicas are independent. -/
theorem skCoupledOverlapMean_zero_nonneg (M : ℕ) (β h : ℝ) :
    0 ≤ skCoupledOverlapMean M β h 0 := by
  refine mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg M)) (integral_nonneg fun g => ?_)
  refine div_nonneg ?_ (skCoupledPartition_pos M β h 0 g).le
  have e : ∑ σ : Fin M → ℤˣ, ∑ τ : Fin M → ℤˣ, (∑ i, ((σ i : ℤ) : ℝ) * ((τ i : ℤ) : ℝ)) *
      Real.exp (skGibbsEnergy M β h g σ + skGibbsEnergy M β h g τ + 0 * ∑ i,
        ((σ i : ℤ) : ℝ) * ((τ i : ℤ) : ℝ)) =
      ∑ i, (∑ σ : Fin M → ℤˣ, ((σ i : ℤ) : ℝ) * Real.exp (skGibbsEnergy M β h g σ)) ^ 2 := by
    simp only [zero_mul, add_zero, Real.exp_add, sq, Finset.sum_mul_sum]
    simp_rw [Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [e]
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

/-- **Gaussian concentration of the coupled log-partition function:**
`ℙ(y ≤ |log Z_{M,λ} - 𝔼 log Z_{M,λ}|) ≤ 2 exp (-y² / (8 β² M))`. -/
theorem measureReal_abs_sub_integral_log_skCoupledPartition_ge_le (M : ℕ) (β h lam : ℝ)
    {y : ℝ} (hy : 0 ≤ y) :
    (Measure.pi fun _ : FinPairs M => gaussianReal 0 1).real
      {g | y ≤ |Real.log (skCoupledPartition M β h lam g) -
        ∫ g', Real.log (skCoupledPartition M β h lam g')
          ∂(Measure.pi fun _ : FinPairs M => gaussianReal 0 1)|} ≤
      2 * Real.exp (-y ^ 2 / (4 * (2 * β ^ 2 * M))) := by
  obtain ⟨a, d, b, hE, hb, -, hv⟩ := exists_sk_coupled_data M β h
  have := measureReal_abs_sub_integral_log_sum_exp_tilt_ge_le a d b hv lam hy
  simpa only [skCoupledPartition_eq hE hb] using this

/-- **The entropy bound behind Proposition 1.9.7.**  If the coupling energy `λ ∑ᵢ σ¹ᵢ σ²ᵢ` is at
least `m` on a set `T` of pairs of configurations, and the Gibbs mass of `T` for the uncoupled
system is at least `e > 0`, then `log Z_{M,λ} - log Z_{M,0} ≥ m + log e`. -/
theorem add_log_le_log_skCoupledPartition_sub {M : ℕ} {β h lam m e : ℝ}
    {T : Finset ((Fin M → ℤˣ) × (Fin M → ℤˣ))}
    (hT : ∀ y ∈ T, m ≤ lam * ∑ i, ((y.1 i : ℤ) : ℝ) * ((y.2 i : ℤ) : ℝ)) (he : 0 < e)
    {g : FinPairs M → ℝ}
    (hg : e ≤ (∑ y ∈ T, Real.exp (skGibbsEnergy M β h g y.1 + skGibbsEnergy M β h g y.2)) /
      ∑ y : (Fin M → ℤˣ) × (Fin M → ℤˣ),
        Real.exp (skGibbsEnergy M β h g y.1 + skGibbsEnergy M β h g y.2)) :
    m + Real.log e ≤
      Real.log (skCoupledPartition M β h lam g) - Real.log (skCoupledPartition M β h 0 g) := by
  have hTne : T.Nonempty := Finset.ne_empty_iff_nonempty.1 fun hT0 => by
    simp only [hT0, Finset.sum_empty, zero_div] at hg
    linarith
  have h1 := log_sum_exp_add_sub_ge
    (fun y : (Fin M → ℤˣ) × (Fin M → ℤˣ) => skGibbsEnergy M β h g y.1 + skGibbsEnergy M β h g y.2)
    (fun y => lam * ∑ i, ((y.1 i : ℤ) : ℝ) * ((y.2 i : ℤ) : ℝ)) m T hTne hT
  simp only [skCoupledPartition_def, zero_mul, add_zero]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h1
  rw [Fintype.sum_prod_type] at hg
  linarith [Real.log_le_log he hg]

/-- **Core of Proposition 1.9.7: a non-negligible Gibbs tail forces a lower bound on `ψ_M(λ)`.**
Let `T` be a set of pairs of configurations on which `λ ∑ᵢ σ¹ᵢ σ²ᵢ ≥ λ M x + |λ| M δ'`, carrying
averaged two-replica Gibbs mass at least `δ' / (2 M)`.  If `M` is so large that
`16 M exp (-(λ² δ'² / (2048 β²)) M) < δ'` (concentration beats the polynomial mass) and
`exp (-(|λ| δ' / 8) M) ≤ δ' / (4 M)` (the entropy term `M⁻¹ log` is negligible), then
`ψ_M(λ) > λ x + (3/4) |λ| δ'`. -/
theorem skCoupledFreeEnergy_gt (M : ℕ) (hM : 0 < M) (β h lam x δ' : ℝ) (hβ : β ≠ 0)
    (hlam : lam ≠ 0) (hδ : 0 < δ') (T : Finset ((Fin M → ℤˣ) × (Fin M → ℤˣ)))
    (hT : ∀ y ∈ T, lam * M * x + |lam| * M * δ' ≤
      lam * ∑ i, ((y.1 i : ℤ) : ℝ) * ((y.2 i : ℤ) : ℝ))
    (hmass : δ' / (2 * M) ≤ ∫ g : FinPairs M → ℝ,
      (∑ y ∈ T, Real.exp (skGibbsEnergy M β h g y.1 + skGibbsEnergy M β h g y.2)) /
        (∑ y : (Fin M → ℤˣ) × (Fin M → ℤˣ),
          Real.exp (skGibbsEnergy M β h g y.1 + skGibbsEnergy M β h g y.2))
        ∂(Measure.pi fun _ : FinPairs M => gaussianReal 0 1))
    (hsmall₁ : 16 * M * Real.exp (-(lam ^ 2 * δ' ^ 2 / (2048 * β ^ 2)) * M) < δ')
    (hsmall₂ : Real.exp (-(|lam| * δ' / 8) * M) ≤ δ' / (4 * M)) :
    lam * x + 3 / 4 * |lam| * δ' < skCoupledFreeEnergy M β h lam := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hs0 : 0 ≤ M * |lam| * δ' / 16 := by positivity
  have hexp : -(M * |lam| * δ' / 16) ^ 2 / (4 * (2 * β ^ 2 * M)) =
      -(lam ^ 2 * δ' ^ 2 / (2048 * β ^ 2)) * M := by
    rw [div_pow, mul_pow, mul_pow, sq_abs]
    field_simp
    ring
  have hcA := measureReal_abs_sub_integral_log_skCoupledPartition_ge_le M β h lam hs0
  have hcB := measureReal_abs_sub_integral_log_skCoupledPartition_ge_le M β h 0 hs0
  rw [hexp] at hcA hcB
  have he : δ' / (2 * M) / 2 = δ' / (4 * M) := by ring
  have hc : 2 * Real.exp (-(lam ^ 2 * δ' ^ 2 / (2048 * β ^ 2)) * M) +
      2 * Real.exp (-(lam ^ 2 * δ' ^ 2 / (2048 * β ^ 2)) * M) < δ' / (2 * M) / 2 := by
    rw [he, lt_div_iff₀ (by positivity)]
    linarith
  have key := lt_integral_sub_of_tail (P := Measure.pi fun _ : FinPairs M => gaussianReal 0 1)
    (fun g => sum_exp_div_sum_exp_mem_Icc
      (fun y : (Fin M → ℤˣ) × (Fin M → ℤˣ) =>
        skGibbsEnergy M β h g y.1 + skGibbsEnergy M β h g y.2) T) hmass
    (ae_of_all _ fun g hg => add_log_le_log_skCoupledPartition_sub hT (by positivity) hg)
    hcA hcB hc
  have hlog := (Real.le_log_iff_exp_le (by positivity)).2 hsmall₂
  rw [he] at key
  rw [skCoupledFreeEnergy_def, ← div_eq_inv_mul, lt_div_iff₀ hM']
  linarith

/-- The Gibbs mass of a set of pairs of configurations is integrable against the disorder. -/
theorem integrable_skCoupled_mass (M : ℕ) (β h : ℝ)
    (T : Finset ((Fin M → ℤˣ) × (Fin M → ℤˣ))) :
    Integrable (fun g : FinPairs M → ℝ =>
      (∑ y ∈ T, Real.exp (skGibbsEnergy M β h g y.1 + skGibbsEnergy M β h g y.2)) /
        ∑ y : (Fin M → ℤˣ) × (Fin M → ℤˣ),
          Real.exp (skGibbsEnergy M β h g y.1 + skGibbsEnergy M β h g y.2))
      (Measure.pi fun _ : FinPairs M => gaussianReal 0 1) :=
  integrable_gibbs_mass
    (fun g (y : (Fin M → ℤˣ) × (Fin M → ℤˣ)) =>
      skGibbsEnergy M β h g y.1 + skGibbsEnergy M β h g y.2)
    (fun y => ((measurable_skGibbsEnergy M β h y.1).add
      (measurable_skGibbsEnergy M β h y.2)).aemeasurable) T

end SK

end SpinGlasses
