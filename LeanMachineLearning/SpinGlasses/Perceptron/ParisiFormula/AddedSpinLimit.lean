/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FreshSpin
import LeanMachineLearning.ForMathlib.Probability.Gibbs.LinearGaussianEnergy
import LeanMachineLearning.ForMathlib.Probability.Gibbs.WeightedIsingSpin
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import TauCeti.Probability.Distributions.Gaussian.Symmetry
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FreshPattern
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MagnetizationFieldFunctional
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import LeanMachineLearning.ForMathlib.Probability.Gibbs.MeanRotationEnergy

/-!
# The limit of the free energy when a spin with a linear Gaussian energy is added

`FreshSpin.lean` computes the limit of the mean of `log ⟨cosh (e + g) exp (b g)⟩` for a Gaussian
field `g`. This file states the result for the Gibbs measure of the system with the new spin `ε`,
which has the energy `ε e + (ε + b) g`. The two assumptions on the new spin are then assumptions
on averages for this Gibbs measure: the mean of `ε` converges to `m`, and `ε` is in the limit
exchangeable with the old spins. A model with a teacher has `b = -m`, and a model without a teacher
has `b = m = 0`.

## Main results

* `SpinGlasses.integral_log_sum_exp_added_spin_sub`: the difference of the mean free energies with
  and without the new spin.
* `SpinGlasses.integral_added_spin_eq_zero`: without an external field the mean of the new spin is
  zero.
* `SpinGlasses.exists_tendsto_stepPathConjugate_eq_of_added_spin`: the limit of this difference.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 7, treats the case without
  a teacher. The version with a teacher is not in that paper.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction Matrix NNReal Topology

namespace SpinGlasses

/-- **The increment of the free energy when an Ising spin is added.** Let the energies `H z s` be
integrable, let `‖v z s‖² ≤ V`, and let `t` be an independent standard Gaussian vector. If the new
spin `ε = ±1` has the energy `b v ⬝ᵥ t + ε (e + v ⬝ᵥ t)`, then the difference of the mean free
energies with and without the new spin is `log 2` plus the mean of
`log ⟨cosh (e + v ⬝ᵥ t) exp (b v ⬝ᵥ t)⟩`, for the Gibbs measure of `H`. -/
theorem integral_log_sum_exp_added_spin_sub {S A K : Type*} [Fintype S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace A] [Fintype K]
    {μ : Measure A} [IsProbabilityMeasure μ] {H : A → S → ℝ}
    (hH : ∀ s, Integrable (fun z => H z s) μ) {v : A → S → K → ℝ}
    (hv : ∀ s, Measurable fun z => v z s) {V : ℝ≥0} (hV : ∀ z s, v z s ⬝ᵥ v z s ≤ V) (e b : ℝ) :
    ∫ z, ∫ t, Real.log (∑ x : S × ℤˣ, Real.exp (H z x.1 +
          (b * v z x.1 ⬝ᵥ t + ((x.2 : ℤ) : ℝ) * (e + v z x.1 ⬝ᵥ t))))
        ∂(Measure.pi fun _ : K => gaussianReal 0 1) ∂μ -
      ∫ z, Real.log (∑ s, Real.exp (H z s)) ∂μ =
    Real.log 2 + ∫ z, ∫ t, Real.log (∫ s, Real.cosh (e + v z s ⬝ᵥ t) *
      Real.exp (b * v z s ⬝ᵥ t) ∂Measure.count.tilted (H z))
        ∂(Measure.pi fun _ : K => gaussianReal 0 1) ∂μ := by
  set P := μ.prod (Measure.pi fun _ : K => gaussianReal 0 1)
  have hg (s : S) : Integrable (fun p : A × (K → ℝ) => v p.1 s ⬝ᵥ p.2) P :=
    integrable_dotProduct_prod_pi_gaussianReal (D := √V) (hv s) fun z i =>
      Real.abs_le_sqrt ((sq _).trans_le ((Finset.single_le_sum
        (f := fun i => v z s i * v z s i) (fun _ _ => mul_self_nonneg _)
          (Finset.mem_univ i)).trans (hV z s)))
  have h1 : Integrable (fun p : A × (K → ℝ) => Real.log (∑ x : S × ℤˣ, Real.exp (H p.1 x.1 +
      (b * v p.1 x.1 ⬝ᵥ p.2 + ((x.2 : ℤ) : ℝ) * (e + v p.1 x.1 ⬝ᵥ p.2))))) P :=
    integrable_log_sum_exp fun x => ((hH x.1).comp_fst _).add (((hg x.1).const_mul b).add
      (((integrable_const e).add (hg x.1)).const_mul _))
  have h2 : Integrable (fun p : A × (K → ℝ) => Real.log (∑ s, Real.exp (H p.1 s))) P :=
    (integrable_log_sum_exp hH).comp_fst _
  have h3 (p : A × (K → ℝ)) := log_sum_exp_add_ising_spin (H p.1) (fun s => b * v p.1 s ⬝ᵥ p.2)
    fun s => e + v p.1 s ⬝ᵥ p.2
  have h4 : Integrable (fun p : A × (K → ℝ) => Real.log (∫ s, Real.cosh (e + v p.1 s ⬝ᵥ p.2) *
      Real.exp (b * v p.1 s ⬝ᵥ p.2) ∂Measure.count.tilted (H p.1))) P :=
    ((h1.sub h2).sub (integrable_const (Real.log 2))).congr (.of_forall fun p => by
      simp only [Pi.sub_apply, h3]
      ring)
  calc _ = ∫ p, Real.log (∑ x : S × ℤˣ, Real.exp (H p.1 x.1 +
            (b * v p.1 x.1 ⬝ᵥ p.2 + ((x.2 : ℤ) : ℝ) * (e + v p.1 x.1 ⬝ᵥ p.2)))) ∂P -
          ∫ p, Real.log (∑ s, Real.exp (H p.1 s)) ∂P := by
        rw [integral_prod _ h1, integral_prod _ h2]
        simp
    _ = ∫ p, (Real.log 2 + Real.log (∫ s, Real.cosh (e + v p.1 s ⬝ᵥ p.2) *
          Real.exp (b * v p.1 s ⬝ᵥ p.2) ∂Measure.count.tilted (H p.1))) ∂P := by
        rw [← integral_sub h1 h2]
        simp only [h3, add_sub_cancel_left]
    _ = _ := by
        rw [integral_add (integrable_const _) h4, integral_prod _ h4]
        simp

/-- Without an external field the mean of the new spin is `0`: the energy `H + ε (v ⬝ᵥ t)` does not
change if `ε` and the centered Gaussian vector `t` change their signs. -/
theorem integral_added_spin_eq_zero {S K : Type*} [Finite S] [Nonempty S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [Fintype K] (H : S → ℝ) (v : S → K → ℝ) :
    ∫ t, ∫ x, ((x.2 : ℤ) : ℝ) ∂(Measure.count.tilted fun x : S × ℤˣ =>
      H x.1 + ((x.2 : ℤ) : ℝ) * v x.1 ⬝ᵥ t) ∂(Measure.pi fun _ : K => gaussianReal 0 1) = 0 := by
  have h (t : K → ℝ) := integral_ising_spin_count_tilted_add H (fun _ => 0) fun s => v s ⬝ᵥ t
  simp only [zero_add] at h
  simp only [h]
  exact integral_eq_zero_of_odd (.of_forall fun t => by
    simp only [dotProduct_neg, Real.sinh_neg, Real.cosh_neg, neg_mul, integral_neg, neg_div])

/-- **The limit of the free energy of an added Ising spin.** Consider finite systems with
random energies `H i z s` and with vectors `v i z s` whose squared norms are at most `V`.
Let `t` be an independent standard Gaussian vector. Add a spin `ε = ±1`, so that the pair `(s, ε)`
has the energy `H + b v ⬝ᵥ t + ε (e + v ⬝ᵥ t)`, with `|b| ≤ 1`. Assume:

* the laws of the arrays of the overlaps `R` and of the products `v s ⬝ᵥ v s'` of independent
  samples of the old system converge, the limit law of the overlaps has the Ghirlanda–Guerra
  identities, and in the limit the product is a nondecreasing function `a` of the overlap, with
  `0 ≤ a 0`;
* the mean of `ε` converges to `m`;
* for two replicas, the difference of the means of `D(R₁₂) ε₁ ε₂` and of `E(R₁₂)` tends to `0`, for
  all bounded continuous `D` and `E` with `E x = D x * x` on `[-1, 1]`.

Then the mean of `log ⟨cosh (e + v ⬝ᵥ t) exp (b v ⬝ᵥ t)⟩` in the old system converges to a number
`L`. By `integral_log_sum_exp_added_spin_sub` the difference of the mean free energies with and
without the new spin converges to `log 2 + L`. The conjugate of the field functional at the
magnetization `m` and at the quantile path of the overlap is an explicit function of `L`, `e`, `b`,
`m` and `a`. -/
theorem exists_tendsto_stepPathConjugate_eq_of_added_spin {ι : Type*} {l : Filter ι} [l.NeBot]
    {S A K : ι → Type} [∀ i, Finite (S i)] [∀ i, Nonempty (S i)] [∀ i, MeasurableSpace (S i)]
    [∀ i, MeasurableSingletonClass (S i)] [∀ i, MeasurableSpace (A i)] [∀ i, Fintype (K i)]
    {R : ∀ i, A i → S i → S i → ℝ} (hR : ∀ i s s', Measurable fun z => R i z s s')
    {v : ∀ i, A i → S i → K i → ℝ} (hv : ∀ i s, Measurable fun z => v i z s) {V : ℝ≥0}
    (hV : ∀ i z s, v i z s ⬝ᵥ v i z s ≤ V) {μ : ∀ i, Measure (A i)}
    [∀ i, IsProbabilityMeasure (μ i)] {H : ∀ i, A i → S i → ℝ}
    (hHm : ∀ i s, Measurable fun z => H i z s)
    {Λ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ)}
    (hΛ : ∀ i, (Λ i : Measure (ℕ → ℕ → ℝ × ℝ)) = (μ i).bind fun z =>
      (Measure.infinitePi fun _ : ℕ => Measure.count.tilted (H i z)).map
        fun σ k k' => (R i z (σ k) (σ k'), v i z (σ k) ⬝ᵥ v i z (σ k')))
    {Λ' : ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ)} (hlim : Tendsto Λ l (𝓝 Λ'))
    {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)} (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure _))
    (hΛΓ : (Λ' : Measure (ℕ → ℕ → ℝ × ℝ)).map (fun X k k' => (X k k').1) = Γ)
    {a : ℝ → ℝ} (ha : Monotone a) (ha0 : 0 ≤ a 0)
    (haΛ : ∀ᵐ X ∂(Λ' : Measure (ℕ → ℕ → ℝ × ℝ)), ∀ k,
      (∀ k', k ≠ k' → (X k k').2 = a (X k k').1) ∧ (X k k).2 = a 1)
    {e b m : ℝ} (hb : |b| ≤ 1) {W : ∀ i, A i → (K i → ℝ) → S i × ℤˣ → ℝ}
    (hW : ∀ i z t x, W i z t x =
      H i z x.1 + (b * v i z x.1 ⬝ᵥ t + ((x.2 : ℤ) : ℝ) * (e + v i z x.1 ⬝ᵥ t)))
    (hmean : Tendsto (fun i => ∫ z, ∫ t, ∫ x, ((x.2 : ℤ) : ℝ) ∂Measure.count.tilted (W i z t)
      ∂(Measure.pi fun _ : K i => gaussianReal 0 1) ∂μ i) l (𝓝 m))
    (hexch : ∀ D E : ℝ →ᵇ ℝ, (∀ x ∈ Icc (-1 : ℝ) 1, E x = D x * x) →
      Tendsto (fun i => ∫ z, ∫ t, ∫ σ : Fin 2 → S i × ℤˣ, D (R i z (σ 0).1 (σ 1).1) *
            ((((σ 0).2 : ℤ) : ℝ) * (((σ 1).2 : ℤ) : ℝ))
          ∂(Measure.pi fun _ => Measure.count.tilted (W i z t))
          ∂(Measure.pi fun _ : K i => gaussianReal 0 1) ∂μ i -
        ∫ z, ∫ t, ∫ σ : Fin 2 → S i × ℤˣ, E (R i z (σ 0).1 (σ 1).1)
          ∂(Measure.pi fun _ => Measure.count.tilted (W i z t))
          ∂(Measure.pi fun _ : K i => gaussianReal 0 1) ∂μ i) l (𝓝 0))
    {p : ℝ → ℝ} (hp : IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p) :
    ∃ L : ℝ, Tendsto (fun i => ∫ z, ∫ t, Real.log (∫ s, Real.cosh (e + v i z s ⬝ᵥ t) *
        Real.exp (b * v i z s ⬝ᵥ t) ∂Measure.count.tilted (H i z))
          ∂(Measure.pi fun _ : K i => gaussianReal 0 1) ∂μ i) l (𝓝 L) ∧
      stepPathConjugate (fun k ζ h => magnetizationFieldFunctional k ζ h m) p =
        ((L - b ^ 2 * (a 1 - ∫ R, a (R 0 1) ∂(Γ : Measure (ℕ → ℕ → ℝ))) / 2 -
          (e + b * (a 1 - ∫ R, a (R 0 1) ∂(Γ : Measure (ℕ → ℕ → ℝ)))) * m +
            (∫ R, R 0 1 * a (R 0 1) ∂(Γ : Measure (ℕ → ℕ → ℝ)) - a 1) / 2 : ℝ) : EReal) := by
  have hp1 (i z) : IsProbabilityMeasure (Measure.count.tilted (H i z)) :=
    isProbabilityMeasure_tilted .of_finite
  have hvm (i) : Measurable (Function.uncurry (v i)) := measurable_from_prod_countable_left (hv i)
  have hRm (i) : Measurable fun x : (A i × S i) × S i => R i x.1.1 x.1.2 x.2 :=
    measurable_from_prod_countable_left fun s' =>
      measurable_from_prod_countable_left (f := fun x : A i × S i => R i x.1 x.2 s')
        fun s => hR i s s'
  -- the averages for the energy `W` are averages for `H` with the weight `cosh L exp V`
  have h1 (i z) (t : K i → ℝ) := integral_ising_spin_count_tilted_add (H i z)
    (fun s => b * v i z s ⬝ᵥ t) fun s => e + v i z s ⬝ᵥ t
  have h2 (i z) (t : K i → ℝ) := integral_pi_count_tilted_add_ising_spin_mul (H i z)
    (fun s => b * v i z s ⬝ᵥ t) fun s => e + v i z s ⬝ᵥ t
  have h3 (i z) (t : K i → ℝ) := integral_pi_count_tilted_add_ising_spin (H i z)
    (fun s => b * v i z s ⬝ᵥ t) fun s => e + v i z s ⬝ᵥ t
  have hW' (i z t) := funext (hW i z t)
  simp only [hW', h1] at hmean
  exact exists_tendsto_stepPathConjugate_eq_of_fresh_spin_dotProduct hRm hvm hV
    (fun i => measurable_count_tilted (H i) (hHm i)) hΛ hlim hΓ hΛΓ ha ha0 haΛ hb hmean
    (fun D E hDE => (hexch D E hDE).congr fun i => by
      simp only [hW', fun z t => h2 i z t fun s s' => D (R i z s s'),
        fun z t => h3 i z t fun s s' => E (R i z s s')]) hp

end SpinGlasses
