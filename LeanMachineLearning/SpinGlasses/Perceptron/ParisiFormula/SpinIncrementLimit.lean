/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.Basic
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.PairLaw
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.AddedSpinLimit
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.LastSpinExchangeability
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PatternIncrement
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RestoredCovariance
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FreshPattern
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.SpinIncrement
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.FiniteHyperbolic
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.DotProduct
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.RotationIncrement
import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
import LeanMachineLearning.ForMathlib.Probability.ReplicaArrayLimit
import LeanMachineLearning.ForMathlib.Topology.Metrizable.PiCountable
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MagnetizationEntropy

/-!
# The increment of the free energy in the number of spins, in the limit

Let the number `N` of spins of perturbed perceptrons tend to infinity, and let the joint arrays of
the overlaps, of the empirical covariances and of the cavity corrections converge to a law for which
the last two are deterministic functions of the overlaps. This is the conclusion of
`RestoredCovariance.lean`. Then the increment of the mean free energy for one more spin converges to
`log 2` plus the Ising entropy of the quantile path of the overlap.

The increment is the free energy of a fresh spin in a Gaussian cavity field, up to an error that is
controlled by the mean square of the cavity correction minus its limit (`SpinIncrement.lean`). This
mean square tends to `0`, because the correction converges to a constant. The fresh spin is
evaluated in `FreshSpin.lean`.

## Main results

* `SpinGlasses.tendsto_integral_sq_cavity_correction_sub`: the mean square of the cavity correction
  minus its limit tends to `0`.
* `SpinGlasses.exists_tendsto_isingEntropy_eq_cavity_field`: the limit of the free energy of the
  last spin in its cavity field, for every activation with a bounded derivative.
* `SpinGlasses.exists_tendsto_isingEntropy_eq_family_spin_increment`: the limit of the increment,
  for a family of activations with uniform bounds.
* `SpinGlasses.exists_forall_neg_le_family_spin_increment`: a lower bound that is uniform in all
  parameters.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Lemma 7.1 and Proposition 7.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Topology Set
open scoped Matrix NNReal

namespace SpinGlasses

open scoped IsingPerturbation PerturbedPerceptron

variable {Θ : Type*} {f : Θ → ℝ → ℝ}

/-- The sampled arrays of the patterns `x` and of the replicas `σ`, if the pattern `b` has the
activation `f (τ b)`: the array of the overlaps and of the empirical covariances
`N⁻¹ ∑ b, f'(field b) f'(field' b)` of the cavity fields of two replicas, and the array of the
corrections `N⁻¹ ∑ b, (f''(field b) - field b * f'(field b))`. For equal activations this is
`patternArray[N, deriv f, deriv (deriv f), x, σ]`. -/
scoped notation "cavityArray[" N ", " f ", " τ ", " x ", " σ "]" =>
  (((fun k k' => (overlap[N, σ k, σ k'], ((N : ℕ) : ℝ)⁻¹ *
      ∑ b, deriv (f (τ b)) patternField[N, σ k, x b] * deriv (f (τ b)) patternField[N, σ k', x b])),
    fun k => ((N : ℕ) : ℝ)⁻¹ * ∑ b, (deriv (deriv (f (τ b))) patternField[N, σ k, x b] -
      patternField[N, σ k, x b] * deriv (f (τ b)) patternField[N, σ k, x b])) :
        (ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))

/-- **The cavity correction converges in mean square.** If the correction of a replica is almost
surely the constant `c` in the array limit, then the mean square of its difference to `c` under the
Gibbs measure of the perturbed perceptron tends to `0`. -/
theorem tendsto_integral_sq_cavity_correction_sub {ι : Type*} {l : Filter ι} {N M : ι → ℕ} {r : ℝ}
    (hr : ∀ i, (M i : ℝ) / N i ≤ r) (hf : ∀ θ, Measurable (f θ)) {D : ℝ}
    (hD : ∀ θ x, |deriv (deriv (f θ)) x - x * deriv (f θ) x| ≤ D) {τ : ∀ i, Fin (M i) → Θ}
    {s : ι → ℝ} {y : ι → ℕ → ℝ} {Λ : ι → ProbabilityMeasure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))}
    {Λ' : ProbabilityMeasure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))}
    (hΛ : ∀ i, (Λ i : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))) =
      (patternLaw[M i, N i].prod tensorField[N i]).bind fun ω =>
        (Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ : Fin (N i) → ℤˣ =>
          energy[N i, f, τ i, s i, y i, σ, ω]).map
            fun σ => cavityArray[N i, f, τ i, ω.1, σ])
    (hlim : Tendsto Λ l (𝓝 Λ')) {c : ℝ}
    (hc : ∀ᵐ X ∂(Λ' : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))), X.2 0 = c) :
    Tendsto (fun i => ∫ z, ∫ σ : Fin (N i) → ℤˣ, ((N i : ℝ)⁻¹ *
      ∑ b, (deriv (deriv (f (τ i b))) patternField[N i, σ, z.1 b] -
        patternField[N i, σ, z.1 b] * deriv (f (τ i b)) patternField[N i, σ, z.1 b]) - c) ^ 2
          ∂(Measure.count.tilted fun σ : Fin (N i) → ℤˣ => energy[N i, f, τ i, s i, y i, σ, z])
            ∂(patternLaw[M i, N i].prod tensorField[N i])) l (𝓝 0) := by
  have hf1 (θ : Θ) := measurable_deriv (f θ)
  have hf2 (θ : Θ) := measurable_deriv (deriv (f θ))
  refine Measure.tendsto_integral_integral_sq_sub_of_ae_eq
    (fun i => measurable_count_tilted _
      (measurable_perturbedPerceptron_energy (fun b => hf (τ i b)) (s i) (y i)))
    (fun i => by fun_prop) hΛ hlim (g := fun X => X.2 0) (by fun_prop) 0
    (F := fun i ω σ => (N i : ℝ)⁻¹ * ∑ b, (deriv (deriv (f (τ i b))) patternField[N i, σ, ω.1 b] -
      patternField[N i, σ, ω.1 b] * deriv (f (τ i b)) patternField[N i, σ, ω.1 b]))
    (fun i => measurable_from_prod_countable_left fun σ => by
      simp only [uncurry_apply_pair]; fun_prop) (fun i ω σ => rfl) (C := r * max D 0)
    (.of_forall fun i ω σ => ?_) hc
  exact Finset.abs_inv_mul_sum_le_of_div_le (Finset.card_fin _).le (hr i) (le_max_right _ _)
    fun _ _ => (hD _ _).trans (le_max_left _ _)

/-- **The free energy of the last spin in the limit.** Let `f` be measurable with a bounded
derivative. If the arrays of the overlaps and of the empirical covariances converge, if the
covariance is in the limit a nondecreasing function `a` of the overlap `R`, and if the last spin is
in the limit exchangeable with the old ones, then the mean of `log ⟨cosh⟩` of the cavity field
converges to a number `L`, and the Ising entropy of the quantile path of the overlap is
`L + (𝔼 R a(R) - a 1) / 2`. -/
theorem exists_tendsto_isingEntropy_eq_cavity_field {ι : Type*} {l : Filter ι} [l.NeBot]
    {N M : ι → ℕ} (hN : Tendsto N l atTop) {r : ℝ} (hr : ∀ i, (M i : ℝ) / N i ≤ r)
    (hfm : ∀ θ, Measurable (f θ)) {D₁ : ℝ} (hD₁ : ∀ θ x, |deriv (f θ) x| ≤ D₁)
    {τ : ∀ i, Fin (M i) → Θ} {s s' : ι → ℝ} {y : ι → ℕ → ℝ}
    {Λ : ι → ProbabilityMeasure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))}
    {Λ' : ProbabilityMeasure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))}
    (hΛ : ∀ i, (Λ i : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))) =
      (patternLaw[M i, N i].prod tensorField[N i]).bind fun ω =>
        (Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ : Fin (N i) → ℤˣ =>
          energy[N i, f, τ i, s i, y i, σ, ω]).map
            fun σ => cavityArray[N i, f, τ i, ω.1, σ])
    (hlim : Tendsto Λ l (𝓝 Λ')) {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)))
    (hΛΓ : (Λ' : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))).map (fun X k k' => (X.1 k k').1) = Γ)
    {a : ℝ → ℝ} (ha : Monotone a) (ha0 : 0 ≤ a 0)
    (haΛ : ∀ᵐ X ∂(Λ' : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))), ∀ k,
      (∀ k', k ≠ k' → (X.1 k k').2 = a (X.1 k k').1) ∧ (X.1 k k).2 = a 1)
    {p : ℝ → ℝ} (hp : IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p)
    {δ : ι → ℝ} (hδ : Tendsto δ l (𝓝 0))
    (hexch : ∀ i, ∀ (F : (Fin 2 → (Fin (N i) → ℤˣ) × ℤˣ) → ℝ) (A : ℝ), (∀ σ, |F σ| ≤ A) →
      |∫ z, ∫ σ, F σ ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted
          fun a : (Fin (N i) → ℤˣ) × ℤˣ => energy[N i + 1, f, τ i, s' i, y i,
            Fin.snoc (α := fun _ => ℤˣ) a.1 a.2, z])
            ∂(patternLaw[M i, N i + 1].prod tensorField[N i + 1]) -
        ∫ z, ∫ t, ∫ σ, F σ ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted
          fun a : (Fin (N i) → ℤˣ) × ℤˣ => energy[N i, f, τ i, s i, y i, a.1, z] +
            ((a.2 : ℤ) : ℝ) * cavity[N i, f, τ i, a.1, z, t])
              ∂(Measure.pi fun _ : Fin (M i) => gaussianReal 0 1)
                ∂(patternLaw[M i, N i].prod tensorField[N i])| ≤ A * δ i) :
    ∃ L : ℝ, Tendsto (fun i => ∫ z, ∫ t, Real.log (∫ σ, Real.cosh cavity[N i, f, τ i, σ, z, t]
          ∂(Measure.count.tilted fun σ : Fin (N i) → ℤˣ => energy[N i, f, τ i, s i, y i, σ, z]))
        ∂(Measure.pi fun _ : Fin (M i) => gaussianReal 0 1)
          ∂(patternLaw[M i, N i].prod tensorField[N i])) l (𝓝 L) ∧
      isingEntropy p = ((L + (∫ R, R 0 1 * a (R 0 1) ∂(Γ : Measure (ℕ → ℕ → ℝ)) - a 1) / 2 : ℝ) :
        EReal) := by
  have hHm (i : ι) (σ : Fin (N i) → ℤˣ) : Measurable fun z : disorder[M i, N i] =>
      energy[N i, f, τ i, s i, y i, σ, z] :=
    measurable_perturbedPerceptron_energy (fun b => hfm (τ i b)) (s i) (y i) σ
  have hGm (i : ι) := measurable_count_tilted
    (fun (z : disorder[M i, N i]) (σ : Fin (N i) → ℤˣ) => energy[N i, f, τ i, s i, y i, σ, z])
      (hHm i)
  have hf1 (θ : Θ) := measurable_deriv (f θ)
  have hsq (i : ι) (c c' : Fin (M i) → ℝ) : ((√(N i : ℝ))⁻¹ • c) ⬝ᵥ ((√(N i : ℝ))⁻¹ • c') =
      (N i : ℝ)⁻¹ * ∑ b, c b * c' b := by
    rw [smul_dotProduct, dotProduct_smul, smul_smul]
    exact congrArg (· * _) (by rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)])
  -- without external field the mean of the new spin is zero by symmetry
  have hmean (i : ι) (z : disorder[M i, N i]) := integral_added_spin_eq_zero
    (fun σ : Fin (N i) → ℤˣ => energy[N i, f, τ i, s i, y i, σ, z])
      fun σ => (√(N i : ℝ))⁻¹ • fun b => deriv (f (τ i b)) patternField[N i, σ, z.1 b]
  simp only [smul_dotProduct, smul_eq_mul] at hmean
  have fresh := exists_tendsto_stepPathConjugate_eq_of_added_spin (l := l)
    (S := fun i => Fin (N i) → ℤˣ) (K := fun i => Fin (M i)) (e := 0) (b := 0) (m := 0)
    (hb := by simp)
    (A := fun i => disorder[M i, N i]) (μ := fun i => patternLaw[M i, N i].prod tensorField[N i])
    (R := fun i _ σ σ' => overlap[N i, σ, σ']) (fun i σ σ' => measurable_const)
    (v := fun i z σ => (√(N i : ℝ))⁻¹ • fun b => deriv (f (τ i b)) patternField[N i, σ, z.1 b])
    (fun i σ => by fun_prop) (V := (r * (D₁ * D₁)).toNNReal)
    (H := fun i z σ => energy[N i, f, τ i, s i, y i, σ, z])
    (W := fun i z t x => energy[N i, f, τ i, s i, y i, x.1, z] +
      ((x.2 : ℤ) : ℝ) * cavity[N i, f, τ i, x.1, z, t])
    (fun i z σ => ?_) hHm (Λ := fun i => (Λ i).map Prod.fst) (fun i => ?_) (Λ' := Λ'.map Prod.fst)
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim continuous_fst) hΓ ?_ ha ha0
    ?_ (fun i z t x => by simp only [zero_mul, zero_add, smul_dotProduct, smul_eq_mul])
    (by simp only [smul_dotProduct, smul_eq_mul, hmean, integral_zero]; exact tendsto_const_nhds)
    (tendsto_integral_cavity_spin_mul_sub hN hfm hδ hexch) hp
  · simpa only [stepPathConjugate_magnetizationFieldFunctional_zero, zero_add, zero_mul, sub_zero,
      smul_dotProduct, smul_eq_mul, Real.exp_zero, mul_one, zero_pow two_ne_zero, zero_div]
      using fresh
  · -- the variance of the cavity field
    rw [hsq]
    refine (le_abs_self _).trans ((Finset.abs_inv_mul_sum_le_of_div_le (Finset.card_fin _).le (hr i)
      (mul_self_nonneg D₁) fun b _ => ?_).trans (Real.le_coe_toNNReal _))
    exact abs_mul_le_mul_of_abs_le (hD₁ _ _) (hD₁ _ _)
  · simp only [hsq]
    rw [ProbabilityMeasure.toMeasure_map, hΛ i, Measure.map_bind
        (Measure.measurable_map_of_measurable_of_measurable_uncurry
          (Measure.measurable_infinitePi_const (hGm i)) (by fun_prop)).aemeasurable (by fun_prop)]
    refine congrArg _ (funext fun ω => ?_)
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  · rw [ProbabilityMeasure.toMeasure_map, Measure.map_map (by fun_prop) (by fun_prop), ← hΛΓ]
    rfl
  · exact (ae_map_iff measurable_fst.aemeasurable
      (measurableSet_setOf_snd_eq_comp_fst ha.measurable (a 1))).2 haΛ

/-- **The increment of the free energy in the number of spins converges to the Ising entropy**
of the quantile path `p` of the overlap, plus `log 2`, if the pattern `b` has the activation
`f (τ i b)`. The family `f` can be infinite: the functions are of class `C ^ 3`, they vanish outside
a common ball, and their third derivatives have a common bound. In particular the entropy of `p` is
finite. -/
theorem exists_tendsto_isingEntropy_eq_family_spin_increment {R D : ℝ} {ι : Type*} {l : Filter ι}
    [l.NeBot] {N M : ι → ℕ} (hN0 : ∀ i, N i ≠ 0) (hN : Tendsto N l atTop) {r : ℝ}
    (hr : ∀ i, (M i : ℝ) / N i ≤ r) (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hR : ∀ θ x, R < ‖x‖ → f θ x = 0) (hD : ∀ θ x, ‖iteratedDeriv 3 (f θ) x‖ ≤ D)
    {τ : ∀ i, Fin (M i) → Θ} {s s' : ι → ℝ} (hs : ∀ i, 0 ≤ s i)
      (hs' : ∀ i, 0 ≤ s' i)
    (hss : Tendsto (fun i => s' i ^ 2 - s i ^ 2) l (𝓝 0))
    (hsN : Tendsto (fun i => s i ^ 2 / ((N i : ℝ) + 1)) l (𝓝 0))
    {y : ι → ℕ → ℝ} (hy : ∀ i q, |y i q| ≤ 2)
    {Λ : ι → ProbabilityMeasure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))}
    {Λ' : ProbabilityMeasure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))}
    (hΛ : ∀ i, (Λ i : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))) =
      (patternLaw[M i, N i].prod tensorField[N i]).bind fun ω =>
        (Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ : Fin (N i) → ℤˣ =>
          energy[N i, f, τ i, s i, y i, σ, ω]).map
            fun σ => cavityArray[N i, f, τ i, ω.1, σ])
    (hlim : Tendsto Λ l (𝓝 Λ')) {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)))
    (hΛΓ : (Λ' : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))).map (fun X k k' => (X.1 k k').1) = Γ)
    {a : ℝ → ℝ} {c : ℝ} (ha : Monotone a) (ha0 : 0 ≤ a 0)
    (hac : c + a 1 = ∫ x, x * a x ∂(Γ : Measure (ℕ → ℕ → ℝ)).map (fun R => R 0 1))
    (haΛ : ∀ᵐ X ∂(Λ' : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))), ∀ k,
      (∀ k', k ≠ k' → (X.1 k k').2 = a (X.1 k k').1) ∧ (X.1 k k).2 = a 1 ∧ X.2 k = c)
    {p : ℝ → ℝ} (hp : IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p) :
    ∃ S : ℝ, isingEntropy p = S ∧ Tendsto (fun i =>
      ∫ z, Real.log (∑ σ : Fin (N i + 1) → ℤˣ,
            Real.exp energy[N i + 1, f, τ i, s' i, y i, σ, z])
              ∂(patternLaw[M i, N i + 1].prod tensorField[N i + 1]) -
          ∫ z, Real.log (∑ σ : Fin (N i) → ℤˣ, Real.exp energy[N i, f, τ i, s i, y i, σ, z])
            ∂(patternLaw[M i, N i].prod tensorField[N i]) - Real.log 2) l (𝓝 S) := by
  have hfm (θ : Θ) := (hf θ).continuous.measurable
  have hr0 : 0 ≤ r := by
    obtain ⟨i⟩ := l.nonempty_of_neBot
    exact (by positivity : (0 : ℝ) ≤ M i / N i).trans (hr i)
  -- the error of the comparison with a linear cavity field
  obtain ⟨C, hC0, hC⟩ := exists_forall_spin_increment_le hf hR hD (max r |c|)
  obtain ⟨-, D₁, D, -, hD₁, -, hD⟩ :=
    exists_forall_abs_le_of_norm_iteratedDeriv_le (by norm_num) hf hR hD
  -- the cavity correction is close to `c` in mean square
  have hms := tendsto_integral_sq_cavity_correction_sub hr hfm hD hΛ hlim
    (haΛ.mono fun X hX => (hX 0).2.2)
  have key := fun i => hC (N i) (M i) (hN0 i) ((hr i).trans (le_max_left _ _)) (τ i) (s i) (s' i)
    (hs i) (hs' i) (y i) (hy i) c (le_max_right _ _) _ le_rfl
  have hδ := ((hms.add (tendsto_inv_atTop_nhds_zero_nat.comp hN)).sqrt.add
    (hss.abs.add hsN)).const_mul C
  simp only [comp_apply, abs_zero, add_zero, Real.sqrt_zero, mul_zero] at hδ
  obtain ⟨L, hL, hS⟩ := exists_tendsto_isingEntropy_eq_cavity_field hN hr hfm
    hD₁ hΛ hlim hΓ hΛΓ ha ha0 (haΛ.mono fun X hX k => ⟨(hX k).1, (hX k).2.1⟩) hp hδ
      fun i F A hF => (key i).2 F A hF
  have hint : ∫ R, R 0 1 * a (R 0 1) ∂(Γ : Measure (ℕ → ℕ → ℝ)) - a 1 = c := by
    have ham := ha.measurable
    rw [integral_map (Measurable.aemeasurable (by fun_prop)) (by fun_prop)] at hac
    linarith
  rw [hint] at hS
  refine ⟨_, hS, ?_⟩
  have h1 := (squeeze_zero_norm (fun i => (key i).1) hδ).add ((hL.const_add (c / 2)))
  rw [show 0 + (c / 2 + L) = L + c / 2 by ring] at h1
  refine h1.congr fun i => ?_
  ring

/-- One more spin decreases the mean of `log ∑ exp` by at most a constant that does not depend on
the activations `f (τ b)` of the patterns, for a family `f`
of functions of class `C ^ 3` that vanish outside a common ball and have a common bound for their
third derivatives. -/
theorem exists_forall_neg_le_family_spin_increment {R D : ℝ} (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hR : ∀ θ x, R < ‖x‖ → f θ x = 0) (hD : ∀ θ x, ‖iteratedDeriv 3 (f θ) x‖ ≤ D)
    {r : ℝ} (hr : 0 ≤ r) : ∃ C, ∀ (N M : ℕ), N ≠ 0 →
      (M : ℝ) / N ≤ r → ∀ (τ : Fin M → Θ) (s s' : ℝ), 0 ≤ s → 0 ≤ s' → |s' ^ 2 - s ^ 2| ≤ 1 →
        s ^ 2 / (N + 1) ≤ 1 → ∀ y : ℕ → ℝ, (∀ q, |y q| ≤ 2) →
          -C ≤ ∫ z, Real.log (∑ σ : Fin (N + 1) → ℤˣ, Real.exp energy[N + 1, f, τ, s', y, σ, z])
              ∂(patternLaw[M, N + 1].prod tensorField[N + 1]) -
            ∫ z, Real.log (∑ σ : Fin N → ℤˣ, Real.exp energy[N, f, τ, s, y, σ, z])
              ∂(patternLaw[M, N].prod tensorField[N]) := by
  obtain ⟨C, hC0, hC⟩ := exists_forall_spin_increment_le hf hR hD r
  obtain ⟨-, -, D, -, -, hD0, hD⟩ :=
    exists_forall_abs_le_of_norm_iteratedDeriv_le (by norm_num) hf hR hD
  refine ⟨C * (√((r * D) ^ 2 + 1) + (1 + 1)), fun N M hN hMN τ s s' hs hs' hss hsN y hy => ?_⟩
  have h := (abs_le.1 (hC N M hN hMN τ s s' hs hs' y hy 0 (by simpa using hr)
    (√((r * D) ^ 2 + 1) + (1 + 1)) ?_).1).1
  · have hcosh : 0 ≤ ∫ z, ∫ t, Real.log (∫ σ : Fin N → ℤˣ, Real.cosh ((√(N : ℝ))⁻¹ *
        ((fun a => deriv (f (τ a)) patternField[N, σ, Prod.fst z a]) ⬝ᵥ t))
          ∂(Measure.count.tilted fun σ : Fin N → ℤˣ => energy[N, f, τ, s, y, σ, z]))
            ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1)
              ∂(patternLaw[M, N].prod tensorField[N]) :=
      integral_nonneg fun z => integral_nonneg fun t => Real.log_nonneg (one_le_integral_cosh _ _)
    have := Real.log_nonneg one_le_two
    linarith
  · refine add_le_add (Real.sqrt_le_sqrt (add_le_add ?_ ?_)) (add_le_add hss hsN)
    · have hb (z : disorder[M, N]) (σ : Fin N → ℤˣ) :
          |((N : ℝ)⁻¹ * ∑ a, (deriv (deriv (f (τ a))) patternField[N, σ, z.1 a] -
            patternField[N, σ, z.1 a] * deriv (f (τ a)) patternField[N, σ, z.1 a]) - 0) ^ 2| ≤
              (r * D) ^ 2 := by
        rw [abs_pow, sub_zero]
        exact pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_inv_mul_sum_le_of_div_le
          (Finset.card_fin M).le hMN hD0 fun _ _ => hD _ _) 2
      exact (le_abs_self _).trans (abs_integral_integral_le_of_forall_abs_le _
        (fun z : disorder[M, N] => Measure.count.tilted fun σ : Fin N → ℤˣ =>
          energy[N, f, τ, s, y, σ, z]) _ hb)
    · exact inv_le_one_of_one_le₀ (Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hN))

end SpinGlasses
