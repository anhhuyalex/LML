/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.ConstraintCavityComparison
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathExchangeable
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathEndpoints
import LeanMachineLearning.ForMathlib.Analysis.Calculus.GronwallBackward
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaAverageContinuity
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaEstimates
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaPairAverageTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiSnoc
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import Statlib.ForMathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Constructions.Pi
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.ConstraintCavityEndpoint
import LeanMachineLearning.ForMathlib.Data.Int.Order.Units
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FreshReplicas
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathAssembly
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathBounds
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathDisorderDerivative

/-!
# Smart-path derivative bounds and endpoint domination (Proposition 2.3.6 and Lemma 2.3.7)

Talagrand Section 2.3, Eqs. (2.66)--(2.67). Setting the variance of the last field `Y` to
`r = α * r̂`, where `α = (M + 1) / (N + 1)` is the constraint-to-spin load ratio and `r̂` is the
endpoint square ratio of (2.36), the Gaussian-row smart-path derivative (Proposition 2.2.3,
`hasDerivAt_integral_integral_pi_perceptron_smart_path_gaussian_rows` at `Fin.last M`) writes
`ν'_t(f)` as `α` times the `replicaPairAverage` difference between `smartPathPotentialKernel` and
`r̂ • lastSpinKernel`. Applying Proposition 2.3.5 (Eq. (2.62), `ConstraintCavityComparison.lean`)
to each of the off-diagonal pair terms over `Option (Option R)` bounds `|ν'_t(f)|` by `α K(D, n)`
times the Hölder pair moment plus the `1 / (N + 1)` first-moment error (Eq. (2.66)).

For nonnegative `f` on `R` replicas (in particular `R = Fin 2` as in Lemma 2.3.7), the `(1, ∞)`
case gives `|ν'_t(f)| ≤ α K₁(D) ν_t(f)` on `(0, 1)`. Together with continuity of `t ↦ ν_t(f)` on
`[0, 1]` (`continuousOn_integral_integral_pi_perceptron_smart_path`) and backward Grönwall
(`le_exp_mul_endpoint_of_exists_hasDerivAt`), this yields `ν_t(f) ≤ exp (α K₁ (1 - t)) ν_1(f)`,
and under the small-load condition `α K(D) ≤ 1` (`K(D) = K₁(D) / log 2`), `ν_t(f) ≤ 2 ν(f)`
(Eq. (2.67)).

The expansion and `2 |R|²` bound for averaged `replicaPairAverage` expressions are in
`ForMathlib/Probability/Gibbs/ReplicaProduct.lean`.

## Main declarations

* `SpinGlasses.exists_hasDerivAt_smartPath_abs_le_holder`,
  `SpinGlasses.exists_hasDerivAt_smartPath_abs_le_first_moment`,
  `SpinGlasses.exists_hasDerivAt_smartPath_abs_le_of_ae_abs_le`: Proposition 2.3.6, Eq. (2.66),
  for interior conjugate exponents and both `(1, ∞)` and `(∞, 1)` endpoints.
* `SpinGlasses.continuousOn_integral_integral_pi_smartPathFieldEnergy`: continuity of
  `t ↦ ν_t(f)` on `[0, 1]` for a general field energy `V` (the perceptron case
  `continuousOn_integral_integral_pi_perceptron_smart_path` is its instance).
* `SpinGlasses.integral_integral_pi_perceptron_smart_path_one_eq`: quenched equality `ν_1 = ν`
  with the Section 2.1 perceptron Gibbs average.
* `SpinGlasses.integral_smartPath_le_two_mul_endpoint`,
  `SpinGlasses.integral_smartPath_fin_two_le_two_mul_perceptron`: Lemma 2.3.7, Eq. (2.67).

**Conventions.** This file formalizes the spin-only observable form `f : (R → PerceptronSpin N) → ℝ`
of Proposition 2.3.6 (disorder-dependent old-row observables are handled directly by the
Proposition 2.3.5 variants in `ConstraintCavityComparison` and `InterpolatingCavityBound`). The
cavity step has `N + 1` spins and `M + 1` constraints (`α = (M + 1) / (N + 1)`); Section 2.4/2.5
callers at total constraint count `M` instantiate these lemmas at `M - 1` when `M ≥ 1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators NNReal ENNReal Topology

namespace SpinGlasses

universe uR

namespace InterpolatingNotation

/-- The overlap of two configurations of `N + 1` spins whose last spin is written separately. -/
scoped notation "R₁₂[" N "](" σ ", " τ ")" =>
  ((∑ i, (((Prod.fst σ i : ℤˣ) : ℤ) : ℝ) * (((Prod.fst τ i : ℤˣ) : ℤ) : ℝ)) +
    (((Prod.snd σ : ℤˣ) : ℤ) : ℝ) * (((Prod.snd τ : ℤˣ) : ℤ) : ℝ)) / ((N : ℝ) + 1)

end InterpolatingNotation

open scoped InterpolatingNotation

/-- The law of the disorder of the smart path with independent standard Gaussian old couplings. -/
local notation "ℙ[" N ", " M ", " v "]" =>
  smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1) v

/-- The Gibbs measure of the smart path of the perceptron at the time `t`. -/
local notation "ν[" N ", " M ", " u ", " t ", " ω "]" =>
  Measure.tilted (smartPathBase N M) (smartPathEnergy u t ω)

/-- The variance `r = α r̂` of the last field, for `M + 1` constraints. -/
local notation "v[" N ", " M ", " u ", " q "]" =>
  Real.toNNReal (((M : ℝ) + 1) / ((N : ℝ) + 1) * perceptronRhat u q)

/-- The law of the disorder for `M + 1` constraints and the variance `r = α r̂`. -/
local notation "ℙ[" N ", " M ", " u ", " q "]" => ℙ[N, M + 1, v[N, M, u, q]]

/-- The law of the disorder without the last constraint, for the same variance `r = α r̂`. -/
local notation "ℙ₀[" N ", " M ", " u ", " q "]" => ℙ[N, M, v[N, M, u, q]]

/-- **Abstract master bound behind Proposition 2.3.6, Eq. (2.66).** If each off-diagonal pair
difference on `Option (Option R)` is bounded by `K_pair * B_err`, then `ν'_t(f)` at variance
`r = α * r̂` (`(α * rhat).toNNReal`) is bounded in absolute value by
`α * (2 |R|² K_pair) * B_err`. -/
theorem exists_hasDerivAt_smartPath_abs_le_of_pair_bound
    {N M : ℕ} {R : Type uR} [Fintype R] [LinearOrder R]
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (q : ℝ)
    {u : ℝ → ℝ} {D : ℝ}
    (hd : ∀ j < 3, Differentiable ℝ (iteratedDeriv j u))
    (hb : ∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D)
    (f : (R → PerceptronSpin N) → ℝ)
    {B_err K_pair : ℝ} :
    (∀ i j : Option (Option R), i ≠ j →
      |(∫ ω, ∫ τ : Option (Option R) → SmartPathState N (M + 1),
          (f (fun r => (τ (some (some r))).1) *
            (((τ i).1.2 : ℤ) : ℝ) * (((τ j).1.2 : ℤ) : ℝ)) *
          (deriv u (smartPathField t ω (τ i) (Fin.last M)) *
            deriv u (smartPathField t ω (τ j) (Fin.last M)))
        ∂(Measure.pi fun _ : Option (Option R) => ν[N, M + 1, u, t, ω]) ∂ℙ[N, M, u, q]) -
      perceptronRhat u q * (∫ ω, ∫ τ : Option (Option R) → SmartPathState N (M + 1),
          f (fun r => (τ (some (some r))).1) *
            (((τ i).1.2 : ℤ) : ℝ) * (((τ j).1.2 : ℤ) : ℝ)
        ∂(Measure.pi fun _ : Option (Option R) => ν[N, M + 1, u, t, ω])
          ∂ℙ[N, M, u, q])| ≤ K_pair * B_err) →
    ∃ d',
      HasDerivAt
        (fun s => ∫ ω, ∫ σ : R → SmartPathState N (M + 1), f (fun r => (σ r).1)
          ∂(Measure.pi fun _ : R => ν[N, M + 1, u, s, ω]) ∂ℙ[N, M, u, q])
        d' t ∧
      |d'| ≤ ((M : ℝ) + 1) / ((N : ℝ) + 1) * (2 * (Fintype.card R : ℝ) ^ 2 * K_pair) * B_err := by
  intro hterm
  obtain ⟨hu, -, -⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  have hα0 : 0 ≤ ((M : ℝ) + 1) / ((N : ℝ) + 1) := by positivity
  have hrhat_b := rhat_mem_Icc (u := u) (D' := |D|)
    (fun x => (hu.abs_deriv_le x).trans (le_abs_self D)) q
    (fun z => integrable_exp_comp_sqrt_mul_add_sqrt_one_sub_mul hu.measurable
      (fun x => hu.le x) q z)
  have hvar_eq : (v[N, M, u, q] : ℝ) = (M + 1) / (N + 1) * perceptronRhat u q :=
    Real.coe_toNNReal _ (mul_nonneg hα0 hrhat_b.1)
  have hderiv := hasDerivAt_integral_integral_pi_perceptron_smart_path_gaussian_rows
    (N := N) (M := M + 1) (R := R) ht hu v[N, M, u, q] (Fin.last M) f
  obtain ⟨C_f, hCf⟩ := Finite.exists_le fun x ↦ |f x|
  have hF : Measurable fun σ : R → SmartPathState N (M + 1) => f fun r => (σ r).1 :=
    (measurable_of_finite f).comp (by fun_prop)
  have hpair := abs_integral_replicaPairAverage_tilted_sub_const_mul_le (P := ℙ[N, M, u, q])
    (μ := smartPathBase N (M + 1)) (measurable_smartPathEnergy hu.measurable t) hF
    (fun _ => hCf _) (U := fun ω => smartPathPotentialKernel u t ω (Fin.last M))
    (measurable_potentialKernel_joint t (Fin.last M)) (K := D * D)
    (fun ω a b => ?_) (V := fun _ => lastSpinKernel)
    (measurable_lastSpinKernel.comp measurable_snd) (fun _ a b => abs_lastSpinKernel_le a b)
    (perceptronRhat u q) (b := K_pair * B_err) fun i j hij => ?_
  · refine ⟨_, hderiv, ?_⟩
    have hfac (x y : ℝ) : ((M + 1 : ℕ) : ℝ) / ((N : ℝ) + 1) * x - v[N, M, u, q] * y =
        ((M : ℝ) + 1) / ((N : ℝ) + 1) * (x - perceptronRhat u q * y) := by
      rw [hvar_eq, Nat.cast_add_one]
      ring
    rw [hfac, abs_mul, abs_of_nonneg hα0]
    exact (mul_le_mul_of_nonneg_left hpair hα0).trans_eq (by ring)
  · simp only [smartPathPotentialKernel_eq, abs_mul, abs_unit_intCast, one_mul]
    exact (abs_mul _ _).symm.trans_le
      (abs_mul_le_mul_of_abs_le (hu.abs_deriv_le _) (hu.abs_deriv_le _))
  · simpa only [smartPathPotentialKernel_eq, lastSpinKernel_eq, mul_assoc] using hterm i j hij

/-- The observable `(ω, a) ↦ f(σ) ε_i ε_j` of old replicas `σ` and two last spins is measurable. -/
private theorem measurable_spin_mul_last_spins {N M : ℕ} {R Ω : Type*} [Finite R]
    [MeasurableSpace Ω] (f : (R → PerceptronSpin N) → ℝ) (i j : Option (Option R)) :
    Measurable fun p : Ω × (Option (Option R) → SmartPathState N M) =>
      f (fun r => (p.2 (some (some r))).1) *
        (((p.2 i).1.2 : ℤ) : ℝ) * (((p.2 j).1.2 : ℤ) : ℝ) := by
  have hε (k : Option (Option R)) :
      Measurable fun p : Ω × (Option (Option R) → SmartPathState N M) =>
        (((p.2 k).1.2 : ℤ) : ℝ) :=
    measurable_units_cast.comp
      (measurable_snd.comp (measurable_fst.comp ((measurable_pi_apply k).comp measurable_snd)))
  exact (((measurable_of_finite f).comp (measurable_pi_iff.2 fun r =>
    measurable_fst.comp ((measurable_pi_apply (some (some r))).comp measurable_snd))).mul
      (hε i)).mul (hε j)

/-- For a function `φ` of the absolute value, `f(σ) ε_i ε_j` on the replicas `Option (Option R)`
has the same average as `f` on the replicas `R`. -/
private theorem integral_comp_abs_spin_mul_last_spins {N M : ℕ} {R Ω : Type*} [Fintype R]
    [MeasurableSpace Ω] {P : Measure Ω} (μ : Ω → Measure (SmartPathState N M))
    [∀ ω, IsProbabilityMeasure (μ ω)] (f : (R → PerceptronSpin N) → ℝ) {φ : ℝ → ℝ}
    (hφ : Measurable φ) (i j : Option (Option R)) :
    (∫ ω, ∫ τ : Option (Option R) → SmartPathState N M,
        φ |f (fun r => (τ (some (some r))).1) *
          (((τ i).1.2 : ℤ) : ℝ) * (((τ j).1.2 : ℤ) : ℝ)| ∂(Measure.pi fun _ => μ ω) ∂P) =
      ∫ ω, ∫ σ : R → SmartPathState N M, φ |f (fun r => (σ r).1)|
        ∂(Measure.pi fun _ => μ ω) ∂P := by
  simp_rw [Int.abs_mul_units_cast_mul_units_cast]
  exact integral_congr_ae (ae_of_all _ fun ω =>
    integral_pi_comp_injective (μ ω) ((Option.some_injective _).comp (Option.some_injective _))
      (fun σ : R → SmartPathState N M => φ |f (fun r => (σ r).1)|)
      (hφ.comp (measurable_spin_only f).norm).aestronglyMeasurable)

/-- **Proposition 2.3.6, Eq. (2.66), `(1, ∞)` endpoint.**
Under (2.7) and `r = α * r̂`, there exists `K ≥ 0` depending only on `|R|` and `D` such that for
every `N, M`, `t ∈ (0, 1)`, `q ∈ [0, 1]` and spin-only observable `f` on `R` replicas,
`|ν'_t(f)| ≤ α K ((2 + 1 / (N + 1)) ν_t(|f|))`. -/
theorem exists_hasDerivAt_smartPath_abs_le_first_moment
    (R : Type uR) [Fintype R] [LinearOrder R] (D : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (N M : ℕ) {t q : ℝ}, t ∈ Set.Ioo (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 →
        ∀ {u : ℝ → ℝ}, (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
        ∀ (f : (R → PerceptronSpin N) → ℝ),
        ∃ d',
          HasDerivAt
            (fun s => ∫ ω, ∫ σ : R → SmartPathState N (M + 1), f (fun r => (σ r).1)
              ∂(Measure.pi fun _ : R => ν[N, M + 1, u, s, ω]) ∂ℙ[N, M, u, q])
            d' t ∧
          |d'| ≤ ((M : ℝ) + 1) / ((N : ℝ) + 1) * K * ((2 + 1 / (N + 1)) *
            ∫ ω, ∫ σ : R → SmartPathState N (M + 1), |f (fun r => (σ r).1)|
              ∂(Measure.pi fun _ : R => ν[N, M + 1, u, t, ω]) ∂ℙ[N, M, u, q]) := by
  obtain ⟨K₂, hK₂0, hK₂⟩ :=
    abs_integral_smartPath_deriv_mul_sub_rhat_le_first_moment (Option (Option R)) D
  refine ⟨2 * (Fintype.card R : ℝ) ^ 2 * K₂, by positivity, ?_⟩
  intro N M t q ht hq u hd hb f
  obtain ⟨hu, -, -⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  obtain ⟨C_f, hCf⟩ := Finite.exists_le fun x ↦ |f x|
  have hμ₀ (ω : SmartPathDisorder N M) : IsProbabilityMeasure ν[N, M, u, t, ω] :=
    isProbabilityMeasure_tilted_perceptron_smart_path_energy hu.measurable hu.le ω t
  have hμ (ω : SmartPathDisorder N (M + 1)) : IsProbabilityMeasure ν[N, M + 1, u, t, ω] :=
    isProbabilityMeasure_tilted_perceptron_smart_path_energy hu.measurable hu.le ω t
  let I₁ : ℝ := ∫ ω, ∫ σ : R → SmartPathState N (M + 1), |f (fun r => (σ r).1)|
    ∂(Measure.pi fun _ : R => ν[N, M + 1, u, t, ω]) ∂ℙ[N, M, u, q]
  let B_err : ℝ := (2 + 1 / (N + 1)) * I₁
  refine (exists_hasDerivAt_smartPath_abs_le_of_pair_bound ht q hd hb f (B_err := B_err)
    (K_pair := K₂) fun i j hij => ?_).imp fun d' h => ⟨h.1, h.2.trans_eq (by ring)⟩
  let g_ij (_ : SmartPathDisorder N M) (a : Option (Option R) → SmartPathState N M) : ℝ :=
    f (fun r => (a (some (some r))).1) * (((a i).1.2 : ℤ) : ℝ) * (((a j).1.2 : ℤ) : ℝ)
  have hg_m : Measurable fun p : SmartPathDisorder N M ×
      (Option (Option R) → SmartPathState N M) => g_ij p.1 p.2 :=
    measurable_spin_mul_last_spins f i j
  have hg_b (ω : SmartPathDisorder N M) (a : Option (Option R) → SmartPathState N M) :
      |g_ij ω a| ≤ C_f :=
    (Int.abs_mul_units_cast_mul_units_cast _ _ _).trans_le (hCf _)
  have hgi (ω : SmartPathDisorder N M) :
      Integrable (g_ij ω) (Measure.pi fun _ => ν[N, M, u, t, ω]) :=
    integrable_of_measurable_bound (hg_m.comp (measurable_prodMk_left (x := ω))) (hg_b ω)
  have hgi₁ := integrable_integral_pi_tilted (P := ℙ₀[N, M, u, q]) (μ := smartPathBase N M)
    (measurable_smartPathEnergy hu.measurable t) (G := fun ω a => |g_ij ω a|)
    (continuous_abs.measurable.comp hg_m) (fun ω a => (abs_abs _).trans_le (hg_b ω a))
  have hb262 := hK₂ N M hij ⟨ht.1.le, ht.2.le⟩ hq v[N, M, u, q] hd hb hg_m (ae_of_all _ hgi) hgi₁
  dsimp only [g_ij] at hb262
  rw [integral_comp_abs_spin_mul_last_spins (φ := fun x => x)
    (fun ω => ν[N, M + 1, u, t, ω]) f measurable_id i j] at hb262
  exact hb262

/-- **Proposition 2.3.6, Eq. (2.66), interior Hölder exponents.**
Under (2.7) and `r = α * r̂`, there exists `K ≥ 0` depending only on `|R|` and `D` (chosen before
`N, M, t, q, u, f, p₁, p₂`) such that for every `t ∈ (0, 1)`, `q ∈ [0, 1]`, conjugate `p₁, p₂` and
spin-only observable `f` on `R` replicas,
`|ν'_t(f)| ≤ α K (ν_t(|f|^{p₁})^{1/p₁} ν_t(|R_{1,2} - q|^{p₂})^{1/p₂} + 1/(N+1) ν_t(|f|))`. -/
theorem exists_hasDerivAt_smartPath_abs_le_holder
    (R : Type uR) [Fintype R] [LinearOrder R] (D : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (N M : ℕ) {t q : ℝ}, t ∈ Set.Ioo (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 →
        ∀ {u : ℝ → ℝ}, (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
        ∀ (f : (R → PerceptronSpin N) → ℝ)
        {p₁ p₂ : ℝ}, p₁.HolderConjugate p₂ →
        ∃ d',
          HasDerivAt
            (fun s => ∫ ω, ∫ σ : R → SmartPathState N (M + 1), f (fun r => (σ r).1)
              ∂(Measure.pi fun _ : R => ν[N, M + 1, u, s, ω]) ∂ℙ[N, M, u, q])
            d' t ∧
          |d'| ≤ ((M : ℝ) + 1) / ((N : ℝ) + 1) * K *
            ((∫ ω, ∫ σ : R → SmartPathState N (M + 1),
                |f (fun r => (σ r).1)| ^ p₁ ∂(Measure.pi fun _ : R => ν[N, M + 1, u, t, ω])
                  ∂ℙ[N, M, u, q]) ^ (1 / p₁) *
              (∫ ω, ∫ a : Fin 2 → SmartPathState N (M + 1),
                |R₁₂[N]((a 0).1, (a 1).1) - q| ^ p₂
                  ∂(Measure.pi fun _ : Fin 2 => ν[N, M + 1, u, t, ω]) ∂ℙ[N, M, u, q]) ^ (1 / p₂) +
              1 / (N + 1) *
                ∫ ω, ∫ σ : R → SmartPathState N (M + 1),
                  |f (fun r => (σ r).1)| ∂(Measure.pi fun _ : R => ν[N, M + 1, u, t, ω])
                    ∂ℙ[N, M, u, q]) := by
  obtain ⟨K₂, hK₂0, hK₂⟩ :=
    abs_integral_smartPath_deriv_mul_sub_rhat_le_holder (Option (Option R)) D
  refine ⟨2 * (Fintype.card R : ℝ) ^ 2 * K₂, by positivity, ?_⟩
  intro N M t q ht hq u hd hb f p₁ p₂ hp
  obtain ⟨hu, -, -⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  obtain ⟨C_f, hCf⟩ := Finite.exists_le fun x ↦ |f x|
  have hμ₀ (ω : SmartPathDisorder N M) : IsProbabilityMeasure ν[N, M, u, t, ω] :=
    isProbabilityMeasure_tilted_perceptron_smart_path_energy hu.measurable hu.le ω t
  have hμ (ω : SmartPathDisorder N (M + 1)) : IsProbabilityMeasure ν[N, M + 1, u, t, ω] :=
    isProbabilityMeasure_tilted_perceptron_smart_path_energy hu.measurable hu.le ω t
  let A₀ : ℝ := ∫ ω, ∫ σ : R → SmartPathState N (M + 1),
    |f (fun r => (σ r).1)| ^ p₁ ∂(Measure.pi fun _ : R => ν[N, M + 1, u, t, ω]) ∂ℙ[N, M, u, q]
  let B₀ : ℝ := ∫ ω, ∫ a : Fin 2 → SmartPathState N (M + 1),
    |R₁₂[N]((a 0).1, (a 1).1) - q| ^ p₂ ∂(Measure.pi fun _ : Fin 2 => ν[N, M + 1, u, t, ω])
      ∂ℙ[N, M, u, q]
  let I₁ : ℝ := ∫ ω, ∫ σ : R → SmartPathState N (M + 1),
    |f (fun r => (σ r).1)| ∂(Measure.pi fun _ : R => ν[N, M + 1, u, t, ω]) ∂ℙ[N, M, u, q]
  let B_err : ℝ := A₀ ^ (1 / p₁) * B₀ ^ (1 / p₂) + 1 / (N + 1) * I₁
  refine (exists_hasDerivAt_smartPath_abs_le_of_pair_bound ht q hd hb f (B_err := B_err)
    (K_pair := K₂) fun i j hij => ?_).imp fun d' h => ⟨h.1, h.2.trans_eq (by ring)⟩
  let g_ij (_ : SmartPathDisorder N M) (a : Option (Option R) → SmartPathState N M) : ℝ :=
    f (fun r => (a (some (some r))).1) * (((a i).1.2 : ℤ) : ℝ) * (((a j).1.2 : ℤ) : ℝ)
  have hg_m : Measurable fun p : SmartPathDisorder N M ×
      (Option (Option R) → SmartPathState N M) => g_ij p.1 p.2 :=
    measurable_spin_mul_last_spins f i j
  have hg_b (ω : SmartPathDisorder N M) (a : Option (Option R) → SmartPathState N M) :
      |g_ij ω a| ≤ C_f :=
    (Int.abs_mul_units_cast_mul_units_cast _ _ _).trans_le (hCf _)
  have hg_pb (ω : SmartPathDisorder N M) (a : Option (Option R) → SmartPathState N M) :
      |(|g_ij ω a| ^ p₁)| ≤ C_f ^ p₁ := by
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_rpow (abs_nonneg _) (hg_b ω a) hp.pos.le
  have hg_pm : Measurable fun p : SmartPathDisorder N M ×
      (Option (Option R) → SmartPathState N M) => |g_ij p.1 p.2| ^ p₁ :=
    (continuous_abs.measurable.comp hg_m).pow_const p₁
  have hgp (ω : SmartPathDisorder N M) :
      Integrable (fun a => |g_ij ω a| ^ p₁) (Measure.pi fun _ => ν[N, M, u, t, ω]) :=
    integrable_of_measurable_bound (hg_pm.comp (f := fun a => (ω, a)) measurable_prodMk_left)
      (hg_pb ω)
  have hgp₁ := integrable_integral_pi_tilted (P := ℙ₀[N, M, u, q]) (μ := smartPathBase N M)
    (measurable_smartPathEnergy hu.measurable t) (G := fun ω a => |g_ij ω a| ^ p₁) hg_pm hg_pb
  have hb262 := hK₂ N M hij ⟨ht.1.le, ht.2.le⟩ hq v[N, M, u, q] hd hb hg_m hp (ae_of_all _ hgp) hgp₁
  dsimp only [g_ij] at hb262
  rw [integral_comp_abs_spin_mul_last_spins (φ := fun x => x)
    (fun ω => ν[N, M + 1, u, t, ω]) f measurable_id i j,
    integral_comp_abs_spin_mul_last_spins (φ := fun x => x ^ p₁)
      (fun ω => ν[N, M + 1, u, t, ω]) f
      (measurable_id.pow_const p₁) i j] at hb262
  exact hb262

/-- **Proposition 2.3.6, Eq. (2.66), `(∞, 1)` endpoint.**
Under (2.7) and `r = α * r̂`, there exists `K ≥ 0` depending only on `|R|` and `D` such that if
`|f σ| ≤ M_f` for all `σ`, then
`|ν'_t(f)| ≤ α K (M_f ν_t(|R_{1,2} - q|) + 1/(N+1) ν_t(|f|))`. -/
theorem exists_hasDerivAt_smartPath_abs_le_of_ae_abs_le
    (R : Type uR) [Fintype R] [LinearOrder R] (D : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (N M : ℕ) {t q : ℝ}, t ∈ Set.Ioo (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 →
        ∀ {u : ℝ → ℝ}, (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
        ∀ (f : (R → PerceptronSpin N) → ℝ) {M_f : ℝ},
        (∀ σ, |f σ| ≤ M_f) →
        ∃ d',
          HasDerivAt
            (fun s => ∫ ω, ∫ σ : R → SmartPathState N (M + 1), f (fun r => (σ r).1)
              ∂(Measure.pi fun _ : R => ν[N, M + 1, u, s, ω]) ∂ℙ[N, M, u, q])
            d' t ∧
          |d'| ≤ ((M : ℝ) + 1) / ((N : ℝ) + 1) * K *
            (M_f * (∫ ω, ∫ a : Fin 2 → SmartPathState N (M + 1),
                |R₁₂[N]((a 0).1, (a 1).1) - q|
                  ∂(Measure.pi fun _ : Fin 2 => ν[N, M + 1, u, t, ω]) ∂ℙ[N, M, u, q]) +
              1 / (N + 1) *
                ∫ ω, ∫ σ : R → SmartPathState N (M + 1),
                  |f (fun r => (σ r).1)| ∂(Measure.pi fun _ : R => ν[N, M + 1, u, t, ω])
                    ∂ℙ[N, M, u, q]) := by
  obtain ⟨K₂, hK₂0, hK₂⟩ :=
    abs_integral_smartPath_deriv_mul_sub_rhat_le_of_ae_abs_le (Option (Option R)) D
  refine ⟨2 * (Fintype.card R : ℝ) ^ 2 * K₂, by positivity, ?_⟩
  intro N M t q ht hq u hd hb f M_f hfb
  obtain ⟨hu, -, -⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  have hμ (ω : SmartPathDisorder N (M + 1)) : IsProbabilityMeasure ν[N, M + 1, u, t, ω] :=
    isProbabilityMeasure_tilted_perceptron_smart_path_energy hu.measurable hu.le ω t
  let J₀ : ℝ := ∫ ω, ∫ a : Fin 2 → SmartPathState N (M + 1),
    |R₁₂[N]((a 0).1, (a 1).1) - q| ∂(Measure.pi fun _ : Fin 2 => ν[N, M + 1, u, t, ω])
      ∂ℙ[N, M, u, q]
  let I₁ : ℝ := ∫ ω, ∫ σ : R → SmartPathState N (M + 1),
    |f (fun r => (σ r).1)| ∂(Measure.pi fun _ : R => ν[N, M + 1, u, t, ω]) ∂ℙ[N, M, u, q]
  let B_err : ℝ := M_f * J₀ + 1 / (N + 1) * I₁
  refine (exists_hasDerivAt_smartPath_abs_le_of_pair_bound ht q hd hb f (B_err := B_err)
    (K_pair := K₂) fun i j hij => ?_).imp fun d' h => ⟨h.1, h.2.trans_eq (by ring)⟩
  let g_ij (_ : SmartPathDisorder N M) (a : Option (Option R) → SmartPathState N M) : ℝ :=
    f (fun r => (a (some (some r))).1) * (((a i).1.2 : ℤ) : ℝ) * (((a j).1.2 : ℤ) : ℝ)
  have hg_m : Measurable fun p : SmartPathDisorder N M ×
      (Option (Option R) → SmartPathState N M) => g_ij p.1 p.2 :=
    measurable_spin_mul_last_spins f i j
  have hOld : ∀ᵐ ω
    ∂ℙ₀[N, M, u, q], ∀ᵐ a ∂(Measure.pi fun _ => ν[N, M, u, t, ω]), |g_ij ω a| ≤ M_f :=
    ae_of_all _ fun _ => ae_of_all _ fun a => by
      dsimp only [g_ij]
      rw [Int.abs_mul_units_cast_mul_units_cast]
      exact hfb _
  have hb262 := hK₂ N M hij ⟨ht.1.le, ht.2.le⟩ hq v[N, M, u, q] hd hb hg_m hOld
  dsimp only [g_ij] at hb262
  rw [integral_comp_abs_spin_mul_last_spins (φ := fun x => x)
    (fun ω => ν[N, M + 1, u, t, ω]) f measurable_id i j] at hb262
  exact hb262

/-! ### Continuity on `[0, 1]`, endpoint identity `ν_1 = ν`, and Lemma 2.3.7, Eq. (2.67) -/

/-- **Continuity of `t ↦ ν_t(f)` on `[0, 1]` for a general field energy.** For a continuous
bounded `V`, any finite law `Pold` of the old couplings, any variance `v` and any spin-only `f`.
At fixed disorder the replica average is continuous in `t`, by
`continuousOn_integral_pi_tilted_of_le`
(the energy is continuous in `t`, and bounded by `B + |y|` on `[0, 1]`); dominated convergence over
the finite disorder law concludes. -/
theorem continuousOn_integral_integral_pi_smartPathFieldEnergy {N M : ℕ}
    {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ] [NeZero ρ] {R : Type uR} [Fintype R]
    {V : (Fin M → ℝ) → ℝ} (hV : Continuous V) {B : ℝ} (hB : ∀ S, |V S| ≤ B)
    {Pold : Measure (Fin M → Fin N → ℝ)} [IsFiniteMeasure Pold] (v : ℝ≥0)
    (f : (R → PerceptronSpin N) → ℝ) :
    ContinuousOn (fun t => ∫ ω, ∫ σ : R → SmartPathState N M, f (fun r => (σ r).1)
        ∂(Measure.pi fun _ : R => (smartBase[ρ, M]).tilted (smartPathFieldEnergy V t ω))
        ∂smartPathDisorder Pold v) (Set.Icc 0 1) := by
  obtain ⟨C, hC⟩ := Finite.exists_le fun x ↦ |f x|
  refine continuousOn_of_dominated (bound := fun _ => |C|) (fun t _ => ?_)
    (fun t _ => ae_of_all _ fun ω => ?_) (integrable_const _) (ae_of_all _ fun ω => ?_)
  · exact (measurable_integral_pi_tilted (measurable_smartPathFieldEnergy hV.measurable t)
      ((measurable_spin_only f).comp measurable_snd)).aestronglyMeasurable
  · have := isProbabilityMeasure_tilted_smartPathFieldEnergy (μ := smartBase[ρ, M])
      hV.measurable (fun S => le_of_abs_le (hB S)) ω t
    rw [Real.norm_eq_abs]
    exact abs_integral_le_of_forall_abs_le _ fun σ => (hC _).trans (le_abs_self _)
  · refine continuousOn_integral_pi_tilted_of_le (μ := smartBase[ρ, M]) (s := Set.Icc (0 : ℝ) 1)
      (fun t _ => (measurable_smartPathFieldEnergy_slice hV.measurable t ω).aemeasurable)
      (fun x => ?_)
      (fun t ht x => le_of_abs_le (abs_smartPathFieldEnergy_le_of_nonneg hB t ht.1 ω x))
      (fun _ _ => (measurable_spin_only f).aestronglyMeasurable) (fun _ => continuousOn_const)
      fun _ _ σ => hC _
    simp only [smartPathFieldEnergy_eq, smartPathField_eq, smartPathFieldNoAux_eq]
    exact Continuous.continuousOn (by fun_prop)

/-- **Continuity of the disorder-averaged smart-path Gibbs expectation on `[0, 1]`.**
The case `V(S) = ∑_k u(S_k)` of `continuousOn_integral_integral_pi_smartPathFieldEnergy`. -/
theorem continuousOn_integral_integral_pi_perceptron_smart_path
    {N M : ℕ}
    {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ] [NeZero ρ] {R : Type uR} [Fintype R]
    {u : ℝ → ℝ} (hu : Continuous u) {B : ℝ} (hB : ∀ x, |u x| ≤ B)
    {Pold : Measure (Fin M → Fin N → ℝ)} [IsFiniteMeasure Pold]
    (v : ℝ≥0) (f : (R → PerceptronSpin N) → ℝ) :
    ContinuousOn
      (fun t => ∫ ω, ∫ σ : R → SmartPathState N M, f (fun r => (σ r).1)
        ∂(Measure.pi fun _ : R => (smartBase[ρ, M]).tilted (smartPathEnergy u t ω))
        ∂smartPathDisorder Pold v)
      (Set.Icc (0 : ℝ) 1) :=
  continuousOn_integral_integral_pi_smartPathFieldEnergy (ρ := ρ) (V := fun S => ∑ k, u (S k))
    (continuous_finsetSum _ fun k _ => hu.comp (continuous_apply k)) (abs_sum_comp_apply_le hB)
    v f

/-- **Disorder-averaged terminal identity `ν_1(F) = ν(F)`.** At `t = 1` the last field `y` and
auxiliary spins drop out (`integral_pi_perceptron_smart_path_one`), and
`MeasurableEquiv.finSuccProd` merges the old couplings `g` and last couplings `a` into the full
`M × (N + 1)` Gaussian matrix of Section 2.1. No hypothesis on `u` or `F` is required. -/
theorem integral_integral_pi_perceptron_smart_path_one_eq
    {N M : ℕ} {R : Type uR} [Fintype R]
    (u : ℝ → ℝ) (v : ℝ≥0) (F : (R → Fin (N + 1) → ℤˣ) → ℝ) :
    ∫ ω, ∫ x : R → SmartPathState N M,
        F (fun r => Fin.snoc (α := fun _ : Fin (N + 1) => ℤˣ) (x r).1.1 (x r).1.2)
        ∂(Measure.pi fun _ : R => (smartPathBase N M).tilted (smartPathEnergy u 1 ω)) ∂ℙ[N, M, v] =
      ∫ g : Fin M → Fin (N + 1) → ℝ, ∫ σ : R → Fin (N + 1) → ℤˣ, F σ
        ∂(Measure.pi fun _ : R =>
          (Measure.count : Measure (Fin (N + 1) → ℤˣ)).tilted
            fun τ : Fin (N + 1) → ℤˣ =>
              ∑ k, u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g k i * ((τ i : ℤ) : ℝ)))
        ∂(Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1) := by
  let γ₁ : Measure ℝ := gaussianReal 0 1
  let Ψ : (Fin M → Fin N → ℝ) × (Fin M → ℝ) → ℝ := fun ga =>
    ∫ x : R → SmartPathState N M,
      F (fun r => Fin.snoc (α := fun _ : Fin (N + 1) => ℤˣ) (x r).1.1 (x r).1.2)
      ∂(Measure.pi fun _ : R => (smartPathBase N M).tilted (smartPathEnergy u 1 (ga, 0)))
  have hpt_y (ω : SmartPathDisorder N M) :
      (∫ x : R → SmartPathState N M,
        F (fun r => Fin.snoc (α := fun _ : Fin (N + 1) => ℤˣ) (x r).1.1 (x r).1.2)
        ∂(Measure.pi fun _ : R => (smartPathBase N M).tilted (smartPathEnergy u 1 ω))) =
      Ψ ω.1 := by
    dsimp only [Ψ]
    have hEn : smartPathEnergy u 1 ω = smartPathEnergy u 1 (ω.1, 0) := by
      funext x
      simp [smartPathEnergy_eq, smartPathField_eq, smartPathFieldNoAux_eq]
    rw [hEn]
  simp_rw [hpt_y]
  rw [smartPathDisorder_eq, integral_prod_fun_fst_of_isProbabilityMeasure]
  rw [← integral_pi_pi_finSuccProd (fun _ : Fin M => γ₁) N Ψ]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  dsimp only [Ψ]
  exact integral_pi_perceptron_smart_path_one u g 0 F

/-- **Lemma 2.3.7, Eq. (2.67), general finite replica type `R`.**
There exists a constant `K(n, D) ≥ 0` (chosen before `N, M, t, q, u, f`) such that under (2.7) and
`r = α * r̂`, whenever `((M + 1) / (N + 1)) * K ≤ 1` and `f ≥ 0` is a spin-only observable on `R`
replicas, `ν_t(f) ≤ 2 ν_1(f)` for every `t ∈ [0, 1]` and `q ∈ [0, 1]`. -/
theorem integral_smartPath_le_two_mul_endpoint
    (R : Type uR) [Fintype R] [LinearOrder R] (D : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (N M : ℕ) {t q : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 →
        ∀ {u : ℝ → ℝ}, (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
        ((M : ℝ) + 1) / ((N : ℝ) + 1) * K ≤ 1 →
        ∀ (f : (R → PerceptronSpin N) → ℝ), (∀ σ, 0 ≤ f σ) →
        (∫ ω, ∫ σ : R → SmartPathState N (M + 1), f (fun r => (σ r).1)
            ∂(Measure.pi fun _ : R => ν[N, M + 1, u, t, ω]) ∂ℙ[N, M, u, q]) ≤
          2 * ∫ ω, ∫ σ : R → SmartPathState N (M + 1), f (fun r => (σ r).1)
            ∂(Measure.pi fun _ : R => ν[N, M + 1, u, 1, ω]) ∂ℙ[N, M, u, q] := by
  obtain ⟨K₀, hK₀, hderiv⟩ := exists_hasDerivAt_smartPath_abs_le_first_moment R D
  let K₁ : ℝ := 3 * K₀
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let K : ℝ := K₁ / Real.log 2
  refine ⟨K, div_nonneg (by positivity) hlog2.le, ?_⟩
  intro N M t q ht hq u hd hb hα f hf0
  obtain ⟨hu, -, -⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  let α : ℝ := ((M : ℝ) + 1) / ((N : ℝ) + 1)
  have hα0 : 0 ≤ α := by dsimp only [α]; positivity
  let g (s : ℝ) : ℝ := ∫ ω, ∫ σ : R → SmartPathState N (M + 1), f (fun r => (σ r).1)
    ∂(Measure.pi fun _ : R => ν[N, M + 1, u, s, ω]) ∂ℙ[N, M, u, q]
  have hg_nonneg (s : ℝ) : 0 ≤ g s :=
    integral_nonneg fun _ => integral_nonneg fun _ => hf0 _
  have hc : ContinuousOn g (Set.Icc (0 : ℝ) 1) :=
    continuousOn_integral_integral_pi_perceptron_smart_path hu.continuous hu.abs_le v[N, M, u, q] f
  have hd_gron (s : ℝ) (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
      ∃ d, HasDerivAt g d s ∧ -(α * K₁ * g s) ≤ d := by
    obtain ⟨d, hd_s, hbd⟩ := hderiv N M hs hq hd hb f
    refine ⟨d, hd_s, ?_⟩
    have habs_f : (∫ ω, ∫ σ : R → SmartPathState N (M + 1), |f (fun r => (σ r).1)|
        ∂(Measure.pi fun _ : R => ν[N, M + 1, u, s, ω]) ∂ℙ[N, M, u, q]) =
        g s := by
      refine integral_congr_ae (ae_of_all _ fun _ => integral_congr_ae (ae_of_all _ fun σ => ?_))
      exact abs_of_nonneg (hf0 _)
    rw [habs_f] at hbd
    have h1N : 1 / ((N : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have h3 : (2 + 1 / ((N : ℝ) + 1)) * g s ≤ 3 * g s :=
      mul_le_mul_of_nonneg_right (by linarith) (hg_nonneg s)
    have hbd' : |d| ≤ α * K₁ * g s := by
      calc |d| ≤ α * K₀ * ((2 + 1 / (N + 1)) * g s) := hbd
        _ ≤ α * K₀ * (3 * g s) := mul_le_mul_of_nonneg_left h3 (mul_nonneg hα0 hK₀)
        _ = α * K₁ * g s := by dsimp only [K₁]; ring
    exact neg_le_of_abs_le hbd'
  have hgron := le_exp_mul_endpoint_of_exists_hasDerivAt hc hd_gron ht
  have h1t : 1 - t ≤ 1 := by linarith [ht.1]
  have hαK₁ : α * K₁ ≤ Real.log 2 := by
    have h1 : α * (K₁ / Real.log 2) ≤ 1 := hα
    have h2 := mul_le_mul_of_nonneg_right h1 hlog2.le
    rwa [one_mul, mul_div_assoc', div_mul_cancel₀ _ hlog2.ne'] at h2
  have hexp_le : Real.exp (α * K₁ * (1 - t)) ≤ 2 := by
    have hprod : α * K₁ * (1 - t) ≤ Real.log 2 := by
      calc α * K₁ * (1 - t) ≤ α * K₁ * 1 :=
            mul_le_mul_of_nonneg_left h1t (mul_nonneg hα0 (by positivity))
        _ = α * K₁ := mul_one _
        _ ≤ Real.log 2 := hαK₁
    calc Real.exp (α * K₁ * (1 - t)) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 hprod
      _ = 2 := Real.exp_log zero_lt_two
  exact hgron.trans (mul_le_mul_of_nonneg_right hexp_le (hg_nonneg 1))

/-- **Lemma 2.3.7, Eq. (2.67), in the book's two-replica perceptron form `ν_t(f) ≤ 2 ν(f)`.**
Specializes `integral_smartPath_le_two_mul_endpoint` to `R = Fin 2` and identifies the right-hand
side `ν_1(f)` with the Section 2.1 `(N + 1)`-spin, `(M + 1)`-constraint perceptron Gibbs average
`ν(f)` via `integral_integral_pi_perceptron_smart_path_one_eq`. -/
theorem integral_smartPath_fin_two_le_two_mul_perceptron (D : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (N M : ℕ) {t q : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 →
        ∀ {u : ℝ → ℝ}, (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
        ((M : ℝ) + 1) / ((N : ℝ) + 1) * K ≤ 1 →
        ∀ (F : (Fin 2 → Fin (N + 1) → ℤˣ) → ℝ), (∀ σ, 0 ≤ F σ) →
        (∫ ω, ∫ σ : Fin 2 → SmartPathState N (M + 1),
            F (fun r => Fin.snoc (α := fun _ : Fin (N + 1) => ℤˣ) (σ r).1.1 (σ r).1.2)
            ∂(Measure.pi fun _ : Fin 2 =>
              ν[N, M + 1, u, t, ω]) ∂ℙ[N, M, u, q]) ≤
          2 * ∫ g : Fin (M + 1) → Fin (N + 1) → ℝ, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ, F σ
            ∂(Measure.pi fun _ : Fin 2 =>
              (Measure.count : Measure (Fin (N + 1) → ℤˣ)).tilted
                fun τ : Fin (N + 1) → ℤˣ =>
                  ∑ k, u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g k i * ((τ i : ℤ) : ℝ)))
            ∂(Measure.pi fun _ : Fin (M + 1) =>
              Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1) := by
  obtain ⟨K, hK0, hmain⟩ := integral_smartPath_le_two_mul_endpoint (Fin 2) D
  refine ⟨K, hK0, ?_⟩
  intro N M t q ht hq u hd hb hα F hF0
  let f : (Fin 2 → PerceptronSpin N) → ℝ :=
    fun a => F (fun r => Fin.snoc (α := fun _ : Fin (N + 1) => ℤˣ) (a r).1 (a r).2)
  have hf0 : ∀ a, 0 ≤ f a := fun _ => hF0 _
  have h1 := hmain N M ht hq hd hb hα f hf0
  have hend := integral_integral_pi_perceptron_smart_path_one_eq (N := N) (M := M + 1)
    u v[N, M, u, q] F
  dsimp only [f] at h1
  rwa [hend] at h1

end SpinGlasses
