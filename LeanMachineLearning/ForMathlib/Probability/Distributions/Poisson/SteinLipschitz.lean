/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.ImmigrationDeath
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.WassersteinOneDuality
import LeanMachineLearning.ForMathlib.Probability.Independence.IntegralIndepFun
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.TotalVariation
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.Moments

/-!
# The Stein-Chen method in the Wasserstein distance

Let `f` be a sequence with increments of norm at most `C`. Integrating the derivative of the
immigration-death semigroup over all times solves the Stein equation of the Poisson law,

`r g (k + 1) - k g k = f k - ∫ f dPo(r)`,

with a solution `g` of norm at most `C`. By the Kantorovich–Rubinstein duality, a law `μ` on `ℕ` is
therefore close to `Po(r)` in the Wasserstein distance `W₁` as soon as
`E (r g (X + 1) - X g X)` is small for all bounded `g`. On `ℕ` the distance `W₁` is at least half
the total variation distance `|μ - ν|(ℕ)`.

For a sum of independent variables with values in `{0, 1}` the expectation can be computed, and it
gives the law of small numbers `W₁(Law(∑ X i), Po(∑ p i)) ≤ 2 ∑ p i ^ 2`.

## Main results

* `ProbabilityTheory.natCast_smul_integral_sub_smul_integral_eq`: the Stein equation.
* `ProbabilityTheory.exists_poisson_stein_solution`: a solution bounded by the increments.
* `ProbabilityTheory.wassersteinEDist_one_poissonMeasure_le`: the bound in `W₁`.
* `ProbabilityTheory.etvDist_poissonMeasure_le`: the bound in total variation.
* `ProbabilityTheory.iIndepFun.integral_stein_sum_bernoulli`: the expectation for sums of
  independent variables with values in `{0, 1}`.
* `ProbabilityTheory.iIndepFun.wassersteinEDist_one_sum_bernoulli_le`: the law of small numbers.

In total variation, Tau Ceti has the law of small numbers with a constant that is better by a
factor of two (`TauCeti.Probability.tvDist_poissonBinomialMeasure_le_two_mul_sum_sq`), and the Stein
equation for indicators of sets (`TauCeti.Probability.poissonSteinSolution_stein`).

## References

* R. van Handel, *Probability in High Dimension*, Problem 9.9(e)–(h).
* L. H. Y. Chen, *Poisson approximation for dependent trials*, Ann. Probab. 3 (1975), 534–545.
-/

open MeasureTheory unitInterval
open scoped NNReal ENNReal

public section

namespace ProbabilityTheory

section SteinEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : ℕ → E} {C : ℝ≥0} {r : ℝ≥0}

/-- **The Stein equation of the Poisson law.** With `P_t` the immigration-death semigroup and
`S k = ∫_0^∞ (P_t f (k + 1) - P_t f k) dt`, we have `k S (k - 1) - r S k = f k - ∫ f dPo(r)`. In
the variable `θ = e ^ (-t)` the integral is over `[0, 1]`. -/
theorem natCast_smul_integral_sub_smul_integral_eq (hf : ∀ n, ‖f (n + 1) - f n‖ ≤ C) (k : ℕ) :
    (k : ℝ) • (∫ θ in (0 : ℝ)..1, ∫ n, (f (n + 1) - f n)
        ∂immigrationDeathLaw r (Set.projIcc 0 1 zero_le_one θ) (k - 1)) -
      (r : ℝ) • (∫ θ in (0 : ℝ)..1, ∫ n, (f (n + 1) - f n)
        ∂immigrationDeathLaw r (Set.projIcc 0 1 zero_le_one θ) k) =
      f k - ∫ n, f n ∂poissonMeasure r := by
  have h2 (n : ℕ) : ‖f (n + 1 + 1) - f (n + 1) - (f (n + 1) - f n)‖ ≤ (C + C : ℝ≥0) :=
    (norm_sub_le _ _).trans (add_le_add (hf (n + 1)) (hf n))
  have hc (j : ℕ) : Continuous fun θ : ℝ ↦ ∫ n, (f (n + 1) - f n)
      ∂immigrationDeathLaw r (Set.projIcc 0 1 zero_le_one θ) j :=
    (continuous_integral_immigrationDeathLaw h2).comp continuous_projIcc
  have hi (c : ℝ) (j : ℕ) : IntervalIntegrable (fun θ ↦ c • ∫ n, (f (n + 1) - f n)
      ∂immigrationDeathLaw r (Set.projIcc 0 1 zero_le_one θ) j) volume 0 1 :=
    ((hc j).const_smul c).intervalIntegrable 0 1
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    ((continuous_integral_immigrationDeathLaw (r := r) (k := k) hf).comp
      continuous_projIcc).continuousOn
    (fun θ hθ ↦ hasDerivAt_integral_immigrationDeathLaw hf hθ) ((hi k (k - 1)).sub (hi r k))
  rw [intervalIntegral.integral_sub (hi k (k - 1)) (hi r k), intervalIntegral.integral_smul,
    intervalIntegral.integral_smul] at h
  simpa using h

/-- **A bounded solution of the Stein equation.** If the increments of `f` have norm at most `C`,
then the equation `r g (k + 1) - k g k = f k - ∫ f dPo(r)` has a solution of norm at most `C`. -/
theorem exists_poisson_stein_solution (r : ℝ≥0) (hf : ∀ n, ‖f (n + 1) - f n‖ ≤ C) :
    ∃ g : ℕ → E, (∀ k, ‖g k‖ ≤ C) ∧
      ∀ k, (r : ℝ) • g (k + 1) - (k : ℝ) • g k = f k - ∫ n, f n ∂poissonMeasure r := by
  refine ⟨fun k ↦ -∫ θ in (0 : ℝ)..1, ∫ n, (f (n + 1) - f n)
    ∂immigrationDeathLaw r (Set.projIcc 0 1 zero_le_one θ) (k - 1), fun k ↦ ?_, fun k ↦ ?_⟩
  · have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := (C : ℝ))
      fun θ _ ↦ (norm_integral_le_of_norm_le_const (ae_of_all
        (immigrationDeathLaw r (Set.projIcc 0 1 zero_le_one θ) (k - 1)) hf)).trans_eq (by simp)
    simpa using h
  · rw [← natCast_smul_integral_sub_smul_integral_eq hf k]
    simp only [Nat.add_sub_cancel]
    module

end SteinEquation

/-- **The Stein-Chen bound in the Wasserstein distance.** If a law `μ` on `ℕ` satisfies
`E (r g (X + 1) - X g X) ≤ S` for all `g` with `|g| ≤ 1` for which `X g X` is integrable, then
`W₁(μ, Po(r)) ≤ S`. No moment of `μ` is assumed. -/
theorem wassersteinEDist_one_poissonMeasure_le {μ : Measure ℕ} [IsProbabilityMeasure μ] {r : ℝ≥0}
    {S : ℝ} (h : ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) → Integrable (fun n : ℕ ↦ (n : ℝ) * g n) μ →
      ∫ n, (r * g (n + 1) - n * g n) ∂μ ≤ S) :
    TauCeti.wassersteinEDist 1 μ (poissonMeasure r) ≤ ENNReal.ofReal S := by
  have hν : TauCeti.HasFiniteMoment 1 (poissonMeasure r) := by
    refine TauCeti.hasFiniteMoment_def.2
      ⟨0, memLp_dist_iff_memLp_edist.1 (memLp_one_iff_integrable.2 ?_)⟩
    simpa [Nat.dist_eq] using integrable_natCast_poissonMeasure r
  refine TauCeti.wassersteinEDist_one_le_of_forall_integrable_lipschitzWith hν fun f hf hfμ ↦
    ENNReal.ofReal_le_ofReal ?_
  have hf1 (n : ℕ) : ‖f (n + 1) - f n‖ ≤ (1 : ℝ≥0) := by
    simpa [dist_eq_norm, Nat.dist_eq] using hf.dist_le_mul (n + 1) n
  obtain ⟨g, hg, hgf⟩ := exists_poisson_stein_solution r hf1
  simp only [smul_eq_mul] at hgf
  have hg1 : Integrable (fun n ↦ (r : ℝ) * g (n + 1)) μ :=
    (Integrable.of_bound .of_discrete 1 (ae_of_all _ fun n ↦ hg (n + 1))).const_mul _
  have hgi : Integrable (fun n : ℕ ↦ (n : ℝ) * g n) μ := by
    refine (hg1.sub (hfμ.sub (integrable_const (∫ n, f n ∂poissonMeasure r)))).congr
      (ae_of_all _ fun n ↦ ?_)
    simp only [Pi.sub_apply, ← hgf n]
    ring
  refine le_of_eq_of_le ?_ (h g hg hgi)
  simp only [hgf]
  rw [integral_sub hfμ (integrable_const _), integral_const, probReal_univ, one_smul]

/-- **The Stein-Chen bound in total variation.** The distance `etvDist` is the total mass of
`|μ - Po(r)|`, which is twice the supremum of `μ A - Po(r) A` over the sets `A`. -/
theorem etvDist_poissonMeasure_le {μ : Measure ℕ} [IsProbabilityMeasure μ] {r : ℝ≥0}
    {S : ℝ} (h : ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) → Integrable (fun n : ℕ ↦ (n : ℝ) * g n) μ →
      ∫ n, (r * g (n + 1) - n * g n) ∂μ ≤ S) :
    etvDist μ (poissonMeasure r) ≤ 2 * ENNReal.ofReal S := by
  have hsep (x y : ℕ) (hxy : x ≠ y) : 1 ≤ edist x y := by
    rw [edist_dist, ← ENNReal.ofReal_one, Nat.dist_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    exact_mod_cast Int.one_le_abs (sub_ne_zero.2 (Nat.cast_injective.ne hxy : (x : ℤ) ≠ y))
  have h1 := TauCeti.mul_etvDist_le_two_mul_wassersteinEDist_one (μ := μ)
    (ν := poissonMeasure r) hsep
  rw [one_mul] at h1
  exact h1.trans (mul_le_mul_right (wassersteinEDist_one_poissonMeasure_le h) 2)

section SmallNumbers

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}

variable [Fintype ι] {X : ι → Ω → ℕ} {p : ι → I} {g : ℕ → ℝ}

/-- **The Stein operator at a sum of independent indicators.** Let `X i` be independent with
`P (X i = 1) = p i` and `P (X i = 0) = 1 - p i`, let `Z = ∑ X i` and `r = ∑ p i`. Then
`E (r g (Z + 1) - Z g Z) = ∑ p i ^ 2 E (g (Z i + 2) - g (Z i + 1))`, where `Z i = Z - X i`. As
`Z i` is independent of `X i`, the last mean is that of `g (Z + 1) - g Z` given `X i = 1`. -/
theorem iIndepFun.integral_stein_sum_bernoulli [DecidableEq ι] (hX : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) Ber((1 : ℕ), 0, p i) P) {C : ℝ} (hg : ∀ n, |g n| ≤ C) :
    ∫ ω, ((∑ i, (p i : ℝ)) * g (∑ i, X i ω + 1) - (∑ i, X i ω : ℕ) * g (∑ i, X i ω)) ∂P =
      ∑ i, (p i : ℝ) ^ 2 * ∫ ω, (g (∑ j ∈ Finset.univ.erase i, X j ω + 2) -
        g (∑ j ∈ Finset.univ.erase i, X j ω + 1)) ∂P := by
  have := hX.isProbabilityMeasure
  set Y : ι → Ω → ℕ := fun i ω ↦ ∑ j ∈ Finset.univ.erase i, X j ω with hY
  have hYm (i : ι) : AEMeasurable (Y i) P :=
    Finset.aemeasurable_fun_sum _ fun j _ ↦ (hlaw j).aemeasurable
  have hXY (i : ι) : IndepFun (X i) (Y i) P := by
    have h := (hX.indepFun_finsetSum_of_notMem₀ (fun j ↦ (hlaw j).aemeasurable)
      (Finset.notMem_erase i Finset.univ)).symm
    simpa [hY, Finset.sum_fn] using h
  have hZ (i : ι) (ω : Ω) : ∑ j, X j ω = X i ω + Y i ω :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  have hb (μ : Measure ℕ) [IsProbabilityMeasure μ] (k : ℕ) : Integrable (fun n ↦ g (n + k)) μ :=
    .of_bound .of_discrete C (ae_of_all _ fun n ↦ hg _)
  have hbΩ {V : Ω → ℕ} (hV : AEMeasurable V P) (k : ℕ) : Integrable (fun ω ↦ g (V ω + k)) P := by
    exact (hb (P.map V) k).comp_aemeasurable hV
  have hZm : AEMeasurable (fun ω ↦ ∑ j, X j ω) P :=
    Finset.aemeasurable_fun_sum _ fun j _ ↦ (hlaw j).aemeasurable
  have hXi (i : ι) : Integrable (fun ω ↦ (X i ω : ℝ)) P :=
    ((hlaw i).map_eq ▸ integrable_bernoulliMeasure 1 0 (p i) fun n : ℕ ↦ (n : ℝ)).comp_aemeasurable
      (hlaw i).aemeasurable
  have hXg (i : ι) : Integrable (fun ω ↦ (X i ω : ℝ) * g (∑ j, X j ω)) P :=
    (hXi i).mul_bdd (c := C) (hbΩ hZm 0).aestronglyMeasurable (ae_of_all _ fun ω ↦ hg _)
  have hmap (k : ℕ) (j : ι) : ∫ n, g (n + k) ∂P.map (Y j) = ∫ ω, g (Y j ω + k) ∂P :=
    integral_map (hYm j) .of_discrete
  have h1 (i : ι) : ∫ ω, g (∑ j, X j ω + 1) ∂P =
      p i * ∫ ω, g (Y i ω + 2) ∂P + (1 - p i) * ∫ ω, g (Y i ω + 1) ∂P := by
    have h := (hXY i).integral_comp_of_hasLaw_bernoulliMeasure (hlaw i) (hYm i)
      (h := fun u v ↦ g (v + (u + 1))) (hb _ 2) (hb _ 1)
    simpa only [hZ i, hmap, smul_eq_mul, add_comm (X i _), add_assoc] using h
  have h2 (i : ι) : ∫ ω, (X i ω : ℝ) * g (∑ j, X j ω) ∂P = p i * ∫ ω, g (Y i ω + 1) ∂P := by
    have h := (hXY i).integral_comp_of_hasLaw_bernoulliMeasure (hlaw i) (hYm i)
      (h := fun u v ↦ (u : ℝ) * g (v + u)) (by simpa using hb _ 1) (by simp)
    simpa [hZ i, hmap, add_comm (X i _)] using h
  have h3 (ω : Ω) : ((∑ i, X i ω : ℕ) : ℝ) * g (∑ i, X i ω) =
      ∑ i, (X i ω : ℝ) * g (∑ j, X j ω) := by
    rw [Nat.cast_sum, Finset.sum_mul]
  simp only [h3]
  rw [integral_sub ((hbΩ hZm 1).const_mul _) (integrable_finsetSum _ fun i _ ↦ hXg i),
    integral_const_mul, integral_finsetSum _ fun i _ ↦ hXg i]
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [h1 i, h2 i, integral_sub (hbΩ (hYm i) 2) (hbΩ (hYm i) 1)]
  ring

/-- **The law of small numbers in the Wasserstein distance.** Let `X i` be independent with
`P (X i = 1) = p i` and `P (X i = 0) = 1 - p i`. Then the law of `∑ X i` has distance at most
`2 ∑ p i ^ 2` from the Poisson law of mean `∑ p i`. -/
theorem iIndepFun.wassersteinEDist_one_sum_bernoulli_le (hX : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) Ber((1 : ℕ), 0, p i) P) :
    TauCeti.wassersteinEDist 1 (P.map fun ω ↦ ∑ i, X i ω)
      (poissonMeasure (∑ i, unitInterval.toNNReal (p i))) ≤
        ENNReal.ofReal (2 * ∑ i, (p i : ℝ) ^ 2) := by
  classical
  have := hX.isProbabilityMeasure
  have hZm : AEMeasurable (fun ω ↦ ∑ j, X j ω) P :=
    Finset.aemeasurable_fun_sum _ fun j _ ↦ (hlaw j).aemeasurable
  refine wassersteinEDist_one_poissonMeasure_le fun g hg _ ↦ ?_
  rw [integral_map hZm .of_discrete]
  have h := hX.integral_stein_sum_bernoulli hlaw hg
  simp only [NNReal.coe_sum, coe_toNNReal]
  rw [h, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) (sq_nonneg _)
  have h2 (ω : Ω) : ‖g (∑ j ∈ Finset.univ.erase i, X j ω + 2) -
      g (∑ j ∈ Finset.univ.erase i, X j ω + 1)‖ ≤ 2 :=
    (norm_sub_le _ _).trans ((add_le_add (hg _) (hg _)).trans_eq one_add_one_eq_two)
  simpa using norm_integral_le_of_norm_le_const (ae_of_all P h2)

end SmallNumbers

end ProbabilityTheory
