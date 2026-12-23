/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FreshSpin
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.LastSpinExchangeability
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PatternIncrement
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RestoredCovariance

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
* `SpinGlasses.exists_tendsto_isingEntropy_eq_family_spin_increment`,
  `SpinGlasses.exists_tendsto_isingEntropy_eq_spin_increment`: the limit of the increment, for a
  finite family of activations and for one activation.
* `SpinGlasses.exists_forall_neg_le_meanLogZ_succ_spin_sub`: a lower bound that is uniform in all
  parameters.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Lemma 7.1 and Proposition 7.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Topology Set
open scoped Matrix NNReal

namespace SpinGlasses

open scoped IsingPerturbation

variable {Θ : Type*} {f : Θ → ℝ → ℝ}

/-- The energy of `σ` in the perceptron with the patterns `z.1` and the perturbation `z.2`. -/
local notation "energy[" N ", " f ", " τ ", " s ", " y ", " σ ", " z "]" =>
  ∑ a, f (τ a) patternField[N, σ, Prod.fst z a] + perturbation[N, s, y, σ, Prod.snd z]

/-- The cavity field `N^{-1/2} ∑ a, f'(field a) t a` of the last spin. -/
local notation "cavity[" N ", " f ", " τ ", " σ ", " z ", " t "]" =>
  (√((N : ℕ) : ℝ))⁻¹ * ((fun b => deriv (f (τ b)) patternField[N, σ, Prod.fst z b]) ⬝ᵥ t)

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
  rcases eq_or_neBot l with rfl | _
  · exact tendsto_bot
  have hf1 (θ : Θ) := measurable_deriv (f θ)
  have hf2 (θ : Θ) := measurable_deriv (deriv (f θ))
  have hms := (Measure.tendsto_integral_of_tendsto_bind_map_infinitePi
    (fun i => measurable_count_tilted _
      (measurable_perturbedPerceptron_energy (fun b => hf (τ i b)) (s i) (y i)))
    (fun i => by fun_prop) hΛ hlim (S := Unit) (e := fun _ => 0) (injective_of_subsingleton _)
    (g := fun X => (X.2 0 - c) ^ 2) (by fun_prop)
    (F := fun i ω ρ => ((N i : ℝ)⁻¹ * ∑ b, (deriv (deriv (f (τ i b))) patternField[N i, ρ (), ω.1 b]
      - patternField[N i, ρ (), ω.1 b] * deriv (f (τ i b)) patternField[N i, ρ (), ω.1 b]) - c) ^ 2)
    (fun i => measurable_from_prod_countable_left fun ρ => by
      simp only [uncurry_apply_pair]; fun_prop) (fun i ω σ => rfl) (C := (r * max D 0 + |c|) ^ 2)
    (.of_forall fun i ω ρ => by
      rw [abs_pow]
      refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) 2
      gcongr
      exact abs_inv_mul_sum_le_of_div_le (hr i) (fun _ => (hD _ _).trans (le_max_left _ _))
        (le_max_right _ _))).2
  have hms0 : ∫ X, (X.2 0 - c) ^ 2 ∂(Λ' : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))) = 0 := by
    refine integral_eq_zero_of_ae (hc.mono fun X hX => ?_)
    simp [hX]
  rw [hms0] at hms
  simp only [fun (i : ι) (z : disorder[M i, N i])
    (ν : Measure (Fin (N i) → ℤˣ)) => integral_pi_unique (ι := Unit) ν fun σ =>
      ((N i : ℝ)⁻¹ * ∑ b, (deriv (deriv (f (τ i b))) patternField[N i, σ, z.1 b] -
        patternField[N i, σ, z.1 b] * deriv (f (τ i b)) patternField[N i, σ, z.1 b]) - c) ^ 2]
      at hms
  exact hms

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
  have hGm (i : ι) := measurable_count_tilted
    (fun (z : disorder[M i, N i]) (σ : Fin (N i) → ℤˣ) => energy[N i, f, τ i, s i, y i, σ, z])
      (measurable_perturbedPerceptron_energy (fun b => hfm (τ i b)) (s i) (y i))
  have hf1 (θ : Θ) := measurable_deriv (f θ)
  let q : ∀ i, disorder[M i, N i] ×
      (Fin (N i) → ℤˣ) → disorder[M i, N i] × (Fin (N i) → ℤˣ) → ℝ × ℝ := fun i x x' =>
    (overlap[N i, x.2, x'.2], (N i : ℝ)⁻¹ *
      ∑ b, deriv (f (τ i b)) patternField[N i, x.2, x.1.1 b] * deriv (f (τ i b))
        patternField[N i, x'.2, x'.1.1 b])
  have hqm (i : ι) : Measurable (uncurry (q i)) := by simp only [q]; fun_prop
  have hG' (i : ι) := Measure.measurable_map_of_measurable_of_measurable_uncurry (hGm i)
    (Φ := Prod.mk) measurable_id
  have hG'p (i : ι) (z : disorder[M i, N i]) : IsProbabilityMeasure ((Measure.count.tilted
      fun σ : Fin (N i) → ℤˣ => energy[N i, f, τ i, s i, y i, σ, z]).map (Prod.mk z)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_prodMk_left.aemeasurable).2 inferInstance
  have hgm (i : ι) : Measurable (uncurry fun (x : disorder[M i, N i] × (Fin (N i) → ℤˣ))
      (t : Fin (M i) → ℝ) => cavity[N i, f, τ i, x.2, x.1, t]) := by
    simp only [dotProduct]; fun_prop
  have hvec (i : ι) (x : disorder[M i, N i] × (Fin (N i) → ℤˣ)) (t : Fin (M i) → ℝ) :
      cavity[N i, f, τ i, x.2, x.1, t] =
        ((√(N i : ℝ))⁻¹ • fun b => deriv (f (τ i b)) patternField[N i, x.2, x.1.1 b]) ⬝ᵥ t := by
    rw [smul_dotProduct, smul_eq_mul]
  have fresh := exists_tendsto_isingEntropy_eq_of_fresh_spin (l := l) hqm
    (v := (r * (D₁ * D₁)).toNNReal) (fun i x => ?_)
    (μ := fun i => patternLaw[M i, N i].prod tensorField[N i]) hG'
    (P := fun i => Measure.pi fun _ : Fin (M i) => gaussianReal 0 1) hgm (fun i => ?_)
    (fun i x => ?_) (fun i x x' => ?_)
    (Λ := fun i => (Λ i).map Prod.fst) (fun i => ?_) (Λ' := Λ'.map Prod.fst)
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim continuous_fst) hΓ ?_ ha ha0
    ?_ (fun D E hE => ?_) hp
  · obtain ⟨L, hL, hS⟩ := fresh
    refine ⟨L, hL.congr fun i => ?_, hS⟩
    exact integral_congr_ae (ae_of_all _ fun z => integral_congr_ae (ae_of_all _ fun t =>
      congrArg Real.log (integral_map measurable_prodMk_left.aemeasurable
        (Measurable.aestronglyMeasurable (by simp only [dotProduct]; fun_prop)))))
  · -- the variance of the cavity field
    refine (le_abs_self _).trans ((abs_inv_mul_sum_le_of_div_le (hr i) (C := D₁ * D₁) (fun b => ?_)
      (mul_self_nonneg _)).trans (Real.le_coe_toNNReal _))
    rw [abs_mul]
    exact mul_le_mul (hD₁ _ _) (hD₁ _ _) (abs_nonneg _) ((abs_nonneg _).trans (hD₁ (τ i b) 0))
  · simp only [hvec]
    exact ⟨fun I => hasGaussianLaw_dotProduct_family fun x : I =>
      (√(N i : ℝ))⁻¹ • fun b => deriv (f (τ i b)) patternField[N i, x.val.2, x.val.1.1 b]⟩
  · simp only [hvec]
    exact integral_dotProduct_pi_gaussianReal _
  · simp only [hvec]
    rw [integral_dotProduct_mul_dotProduct_pi_gaussianReal, smul_dotProduct, dotProduct_smul,
      smul_smul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    rfl
  · rw [← Measure.bind_map_array_infinitePi_prodMk (hG' i) (hqm i),
      ProbabilityMeasure.toMeasure_map, hΛ i, Measure.map_bind
        (Measure.measurable_map_of_measurable_of_measurable_uncurry
          (Measure.measurable_infinitePi_const (hGm i)) (by fun_prop)).aemeasurable (by fun_prop)]
    refine congrArg _ (funext fun ω => ?_)
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  · rw [ProbabilityMeasure.toMeasure_map, Measure.map_map (by fun_prop) (by fun_prop), ← hΛΓ]
    rfl
  · rw [ProbabilityMeasure.toMeasure_map, ae_map_iff measurable_fst.aemeasurable]
    · exact haΛ
    · have ham := ha.measurable
      simp only [Set.ofPred_forall, Set.ofPred_and]
      exact .iInter fun k => (MeasurableSet.iInter fun k' => .iInter fun _ =>
        measurableSet_eq_fun (by fun_prop) (by fun_prop)).inter
          (measurableSet_eq_fun (by fun_prop) (by fun_prop))
  · refine (tendsto_integral_cosh_tilt_fresh_spin_sub hN hfm hδ
      hexch D E hE).congr fun i => ?_
    refine congrArg₂ (· - ·) (integral_congr_ae (ae_of_all _ fun z => integral_congr_ae
      (ae_of_all _ fun t => ?_))) (integral_congr_ae (ae_of_all _ fun z => integral_congr_ae
        (ae_of_all _ fun t => ?_)))
    · dsimp only
      rw [integral_map measurable_prodMk_left.aemeasurable (Measurable.aestronglyMeasurable ?_),
        integral_pi_map (fun _ => measurable_prodMk_left) (Measurable.aestronglyMeasurable ?_)]
      · simp only [dotProduct]; fun_prop
      · simp only [dotProduct]; fun_prop
    · dsimp only
      rw [integral_map measurable_prodMk_left.aemeasurable (Measurable.aestronglyMeasurable ?_),
        integral_pi_map (fun _ => measurable_prodMk_left) (Measurable.aestronglyMeasurable ?_)]
      · simp only [dotProduct]; fun_prop
      · simp only [dotProduct]; fun_prop

/-- **The increment of the free energy in the number of spins converges to the Ising entropy**
of the quantile path `p` of the overlap, plus `log 2`, if the pattern `b` has the activation
`f (τ i b)` of a finite family. In particular the entropy of `p` is finite. -/
theorem exists_tendsto_isingEntropy_eq_family_spin_increment [Finite Θ] {ι : Type*} {l : Filter ι}
    [l.NeBot] {N M : ι → ℕ} (hN0 : ∀ i, N i ≠ 0) (hN : Tendsto N l atTop) {r : ℝ}
    (hr : ∀ i, (M i : ℝ) / N i ≤ r) (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hfc : ∀ θ, HasCompactSupport (f θ)) {τ : ∀ i, Fin (M i) → Θ} {s s' : ι → ℝ} (hs : ∀ i, 0 ≤ s i)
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
  obtain ⟨D₁, hD₁⟩ := Finite.exists_forall_forall_le (g := fun θ x => |deriv (f θ) x|) fun θ =>
    (hfc θ).deriv.exists_bound_of_continuous ((hf θ).continuous_deriv (by norm_num))
  obtain ⟨D, hD⟩ := Finite.exists_forall_forall_le
    (g := fun θ x => |deriv (deriv (f θ)) x - x * deriv (f θ) x|) fun θ =>
      (hfc θ).exists_forall_abs_deriv_deriv_sub_mul_deriv_le ((hf θ).of_le (by norm_num))
  have hr0 : 0 ≤ r := by
    obtain ⟨i⟩ := l.nonempty_of_neBot
    exact (by positivity : (0 : ℝ) ≤ M i / N i).trans (hr i)
  -- the cavity correction is close to `c` in mean square
  have hms := tendsto_integral_sq_cavity_correction_sub hr hfm hD hΛ hlim
    (haΛ.mono fun X hX => (hX 0).2.2)
  -- the error of the comparison with a linear cavity field
  obtain ⟨C, hC0, hC⟩ := exists_forall_spin_increment_le hf hfc (r := max r |c|)
    (hr0.trans (le_max_left _ _))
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

/-- **The increment of the free energy in the number of spins converges to the Ising entropy**
of the quantile path `p` of the overlap, plus `log 2`. This is the case of equal
activations of `exists_tendsto_isingEntropy_eq_family_spin_increment`. -/
theorem exists_tendsto_isingEntropy_eq_spin_increment {ι : Type*} {l : Filter ι} [l.NeBot]
    {N M : ι → ℕ} (hN0 : ∀ i, N i ≠ 0) (hN : Tendsto N l atTop) {r : ℝ}
    (hr : ∀ i, (M i : ℝ) / N i ≤ r) {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (hfc : HasCompactSupport f)
    {s s' : ι → ℝ} (hs : ∀ i, 0 ≤ s i) (hs' : ∀ i, 0 ≤ s' i)
    (hss : Tendsto (fun i => s' i ^ 2 - s i ^ 2) l (𝓝 0))
    (hsN : Tendsto (fun i => s i ^ 2 / ((N i : ℝ) + 1)) l (𝓝 0))
    {y : ι → ℕ → ℝ} (hy : ∀ i q, |y i q| ≤ 2)
    {Λ : ι → ProbabilityMeasure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))}
    {Λ' : ProbabilityMeasure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))}
    (hΛ : ∀ i, (Λ i : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))) =
      (patternLaw[M i, N i].prod tensorField[N i]).bind fun ω =>
        (Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ : Fin (N i) → ℤˣ =>
          energy[N i, fun _ : Unit => f, fun _ => (), s i, y i, σ, ω]).map
            fun σ => patternArray[N i, deriv f, deriv (deriv f), ω.1, σ])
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
            Real.exp energy[N i + 1, fun _ : Unit => f, fun _ => (), s' i, y i, σ, z])
              ∂(patternLaw[M i, N i + 1].prod tensorField[N i + 1]) -
          ∫ z, Real.log (∑ σ : Fin (N i) → ℤˣ, Real.exp energy[N i, fun _ : Unit => f, fun _ => (),
            s i, y i, σ, z]) ∂(patternLaw[M i, N i].prod tensorField[N i]) - Real.log 2) l (𝓝 S) :=
  exists_tendsto_isingEntropy_eq_family_spin_increment (f := fun _ : Unit => f)
    (τ := fun _ _ => ()) hN0 hN hr (fun _ => hf) (fun _ => hfc) hs hs' hss hsN hy hΛ hlim hΓ hΛΓ ha
    ha0 hac haΛ hp

/-- One more spin decreases the mean of `log ∑ exp` by at most a constant that does not depend on
the activations `f (τ b)` of the patterns, for a finite family `f`. -/
theorem exists_forall_neg_le_family_spin_increment [Finite Θ] (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hfc : ∀ θ, HasCompactSupport (f θ)) {r : ℝ} (hr : 0 ≤ r) : ∃ C, ∀ (N M : ℕ), N ≠ 0 →
      (M : ℝ) / N ≤ r → ∀ (τ : Fin M → Θ) (s s' : ℝ), 0 ≤ s → 0 ≤ s' → |s' ^ 2 - s ^ 2| ≤ 1 →
        s ^ 2 / (N + 1) ≤ 1 → ∀ y : ℕ → ℝ, (∀ q, |y q| ≤ 2) →
          -C ≤ ∫ z, Real.log (∑ σ : Fin (N + 1) → ℤˣ, Real.exp energy[N + 1, f, τ, s', y, σ, z])
              ∂(patternLaw[M, N + 1].prod tensorField[N + 1]) -
            ∫ z, Real.log (∑ σ : Fin N → ℤˣ, Real.exp energy[N, f, τ, s, y, σ, z])
              ∂(patternLaw[M, N].prod tensorField[N]) := by
  obtain ⟨C, hC0, hC⟩ := exists_forall_spin_increment_le hf hfc hr
  obtain ⟨D, hD0, hD⟩ := Finite.exists_ge_forall_forall_le (c := (0 : ℝ))
    (g := fun θ x => |deriv (deriv (f θ)) x - x * deriv (f θ) x|) fun θ =>
      (hfc θ).exists_forall_abs_deriv_deriv_sub_mul_deriv_le ((hf θ).of_le (by norm_num))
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
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_inv_mul_sum_le_of_div_le hMN (fun _ => hD _ _)
          hD0) 2
      exact (le_abs_self _).trans (abs_integral_integral_le_of_forall_abs_le _
        (fun z : disorder[M, N] => Measure.count.tilted fun σ : Fin N → ℤˣ =>
          energy[N, f, τ, s, y, σ, z]) _ hb)
    · exact inv_le_one_of_one_le₀ (Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hN))

/-- One more spin decreases the mean of `log ∑ exp` by at most a constant. This is the case of
equal activations of `exists_forall_neg_le_family_spin_increment`. -/
theorem exists_forall_neg_le_meanLogZ_succ_spin_sub {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f)
    (hfc : HasCompactSupport f) {r : ℝ} (hr : 0 ≤ r) : ∃ C, ∀ (N M : ℕ), N ≠ 0 →
      (M : ℝ) / N ≤ r → ∀ s s' : ℝ, 0 ≤ s → 0 ≤ s' → |s' ^ 2 - s ^ 2| ≤ 1 →
        s ^ 2 / (N + 1) ≤ 1 → ∀ y : ℕ → ℝ, (∀ q, |y q| ≤ 2) →
          -C ≤ meanLogZ[N + 1, M, f, s', y] - meanLogZ[N, M, f, s, y] := by
  obtain ⟨C, hC⟩ := exists_forall_neg_le_family_spin_increment (f := fun _ : Unit => f)
    (fun _ => hf) (fun _ => hfc) hr
  exact ⟨C, fun N M hN hMN => hC N M hN hMN fun _ => ()⟩

end SpinGlasses
