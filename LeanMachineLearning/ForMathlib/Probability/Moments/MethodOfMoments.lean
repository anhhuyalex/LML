/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Moments.IntegrableExpMul
import TauCeti.Probability.CramerWold
import TauCeti.Probability.Moments.WeakConvergence

/-!
# The multivariate method of moments

Let `X n` be random vectors with finitely many coordinates whose mixed moments
`𝔼 ∏ i, (X n i) ^ m i` converge to those of a random vector `Y`. If all linear combinations of the
coordinates of `Y` have finite exponential moments, for example if `Y` is Gaussian, then `X n`
converges to `Y` in distribution. The proof combines the Cramér–Wold theorem with the method of
moments on the real line (`MeasureTheory.tendstoInDistribution_of_tendsto_integral_pow` of Tau
Ceti).

## Main results

* `MeasureTheory.tendstoInDistribution_of_tendsto_integral_inner_pow`: random vectors in a finite
  dimensional inner product space, from the moments of all projections.
* `MeasureTheory.tendstoInDistribution_of_tendsto_integral_prod_pow`: random vectors in `ι → ℝ`,
  from the mixed moments of the coordinates.
* `MeasureTheory.tendsto_integral_integral_of_tendsto_integral_prod_pow`: the same for bounded
  random vectors of the form `X n ω ξ`, where `ξ` is drawn from a random law `κ n ω`, as in the
  averages over disorder and Gibbs measure of statistical mechanics.
* `MeasureTheory.integrable_prod_pow_of_integrable_pow`: if all moments of the coordinates of a
  random vector are finite, then all its mixed moments are finite.

## References

* P. Billingsley, *Probability and Measure*, 3rd ed., Wiley, 1995, Sections 29 and 30.
-/

public section

open Filter Finset
open scoped RealInnerProductSpace Topology

namespace MeasureTheory

variable {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : (n : ℕ) → Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'}
  [IsProbabilityMeasure P']

/-- **The method of moments in a finite dimensional inner product space.** If all moments of every
projection `⟪X n, t⟫` converge to those of `⟪Y, t⟫`, and `⟪Y, t⟫` has a finite exponential moment
for every `t`, then `X n` converges to `Y` in distribution. -/
theorem tendstoInDistribution_of_tendsto_integral_inner_pow {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {X : (n : ℕ) → Ω n → E} {Y : Ω' → E} (hX : ∀ n, AEMeasurable (X n) (P n))
    (hY : AEMeasurable Y P')
    (hint : ∀ t (k : ℕ), ∀ᶠ n in atTop, Integrable (fun ω => ⟪X n ω, t⟫ ^ (2 * k)) (P n))
    (hexp : ∀ t, Integrable (fun ω => Real.exp ⟪Y ω, t⟫) P')
    (h : ∀ t (k : ℕ),
      Tendsto (fun n => ∫ ω, ⟪X n ω, t⟫ ^ k ∂P n) atTop (𝓝 (∫ ω, ⟪Y ω, t⟫ ^ k ∂P'))) :
    TendstoInDistribution X atTop Y P P' := by
  refine TauCeti.tendstoInDistribution_iff_tendstoInDistribution_inner_dep.2 fun t =>
    tendstoInDistribution_of_tendsto_integral_pow (fun n => by fun_prop) (by fun_prop)
      (.of_integrable_exp_mul_abs one_pos ?_) (hint t) (h t)
  refine (integrable_map_measure (by fun_prop) (by fun_prop)).2 ?_
  refine ProbabilityTheory.integrable_exp_mul_abs (X := fun ω => ⟪Y ω, t⟫) (t := 1) ?_ ?_
  · simpa only [one_mul] using hexp t
  · simpa only [neg_mul, one_mul, inner_neg_right] using hexp (-t)

/-- If all powers of every `Y i` are integrable, then all mixed moments of the family `Y` are
finite. -/
theorem integrable_prod_pow_of_integrable_pow {α ι : Type*} {mα : MeasurableSpace α}
    {μ : Measure α} [IsFiniteMeasure μ] (s : Finset ι) {Y : ι → α → ℝ}
    (hY : ∀ i ∈ s, ∀ k : ℕ, Integrable (fun ω => Y i ω ^ k) μ) (m : ι → ℕ) :
    Integrable (fun ω => ∏ i ∈ s, Y i ω ^ m i) μ := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hc : (#s : ENNReal) ≠ 0 := by simpa using hs.ne_empty
  have hLp : ∀ i ∈ s, MemLp (fun ω => Y i ω ^ m i) (#s) μ := fun i hi =>
    (integrable_norm_rpow_iff (hY i hi (m i)).aestronglyMeasurable hc (by simp)).1 (by
      simpa only [ENNReal.toReal_natCast, Real.rpow_natCast, norm_pow, ← pow_mul] using
        (hY i hi (m i * #s)).norm)
  have h := MemLp.prod hLp
  rw [sum_const, nsmul_eq_mul, ENNReal.mul_inv_cancel hc (by simp)] at h
  rw [inv_one, memLp_one_iff_integrable] at h
  exact h.congr (.of_forall fun ω => by simp)

/-- **The method of moments for mixed moments.** If all mixed moments of the coordinates of the
random vectors `X n` converge to those of `Y`, and every linear combination of the coordinates of
`Y` has a finite exponential moment, then `X n` converges to `Y` in distribution. -/
theorem tendstoInDistribution_of_tendsto_integral_prod_pow {ι : Type*} [Fintype ι]
    {X : (n : ℕ) → Ω n → ι → ℝ} {Y : Ω' → ι → ℝ} (hX : ∀ n, AEMeasurable (X n) (P n))
    (hY : AEMeasurable Y P')
    (hXi : ∀ n i (k : ℕ), Integrable (fun ω => X n ω i ^ k) (P n))
    (hexp : ∀ t : ι → ℝ, Integrable (fun ω => Real.exp (∑ i, t i * Y ω i)) P')
    (h : ∀ m : ι → ℕ, Tendsto (fun n => ∫ ω, ∏ i, X n ω i ^ m i ∂P n) atTop
      (𝓝 (∫ ω, ∏ i, Y ω i ^ m i ∂P'))) :
    TendstoInDistribution X atTop Y P P' := by
  classical
  have hXm (n : ℕ) (m : ι → ℕ) : Integrable (fun ω => ∏ i, X n ω i ^ m i) (P n) :=
    integrable_prod_pow_of_integrable_pow univ (Y := fun i ω => X n ω i) (fun i _ => hXi n i) m
  have hYm (m : ι → ℕ) : Integrable (fun ω => ∏ i, Y ω i ^ m i) P' :=
    integrable_prod_pow_of_integrable_pow univ (Y := fun i ω => Y ω i) (fun i _ =>
      ProbabilityTheory.integrable_pow_of_integrable_exp_mul one_ne_zero
        (by simpa [Pi.single_apply] using hexp (Pi.single i 1))
        (by simpa [Pi.single_apply] using hexp (Pi.single i (-1)))) m
  -- the power of a linear combination is a combination of monomials
  have hpow (t x : ι → ℝ) (k : ℕ) : (∑ i, t i * x i) ^ k = ∑ m ∈ piAntidiag univ k,
      (Nat.multinomial univ m * ∏ i, t i ^ m i) * ∏ i, x i ^ m i := by
    simp only [sum_pow_eq_sum_piAntidiag, mul_pow, prod_mul_distrib, mul_assoc]
  have hinner (x : ι → ℝ) (t : EuclideanSpace ℝ ι) :
      ⟪WithLp.toLp 2 x, t⟫ = ∑ i, t.ofLp i * x i := by
    simp [PiLp.inner_apply]
  have hL : Continuous (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) := by fun_prop
  have key : TendstoInDistribution (fun n ω => WithLp.toLp 2 (X n ω)) atTop
      (fun ω => WithLp.toLp 2 (Y ω)) P P' := by
    refine tendstoInDistribution_of_tendsto_integral_inner_pow
      (fun n => hL.measurable.comp_aemeasurable (hX n)) (hL.measurable.comp_aemeasurable hY)
      (fun t k => .of_forall fun n => ?_) (fun t => ?_) fun t k => ?_
    · simp only [hinner, hpow]
      exact integrable_finsetSum _ fun m _ => (hXm n m).const_mul _
    · simpa only [hinner] using hexp t.ofLp
    · simp only [hinner, hpow]
      rw [integral_finsetSum _ fun m _ => (hYm m).const_mul _]
      simp only [integral_finsetSum _ fun m _ => (hXm _ m).const_mul _, integral_const_mul]
      exact tendsto_finsetSum _ fun m _ => (h m).const_mul _
  exact key.continuous_comp (g := WithLp.ofLp) (by fun_prop)

/-- **The method of moments for averages over a random law.** Let `κ n ω` be a random probability
measure on `Ξ n`, and let `X n ω ξ` be bounded random vectors for each `n`. If all mixed moments
`𝔼 ∫ ∏ i, (X n ω ξ i) ^ m i ∂κ n ω` converge to those of `Y`, and every linear combination of the
coordinates of `Y` has a finite exponential moment, then `𝔼 ∫ f (X n ω ξ) ∂κ n ω → 𝔼 f(Y)` for every
bounded continuous function `f`. -/
theorem tendsto_integral_integral_of_tendsto_integral_prod_pow {ι : Type*} [Fintype ι]
    {Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ξ n)] {κ : (n : ℕ) → Ω n → Measure (Ξ n)}
    [∀ n ω, IsProbabilityMeasure (κ n ω)] (hκ : ∀ n, Measurable (κ n))
    {X : (n : ℕ) → Ω n → Ξ n → ι → ℝ} (hX : ∀ n, Measurable fun p : Ω n × Ξ n => X n p.1 p.2)
    {C : ℕ → ℝ} (hC : ∀ n ω ξ i, |X n ω ξ i| ≤ C n) {Y : Ω' → ι → ℝ} (hY : AEMeasurable Y P')
    (hexp : ∀ t : ι → ℝ, Integrable (fun ω => Real.exp (∑ i, t i * Y ω i)) P')
    (h : ∀ m : ι → ℕ, Tendsto (fun n => ∫ ω, ∫ ξ, ∏ i, X n ω ξ i ^ m i ∂κ n ω ∂P n) atTop
      (𝓝 (∫ ω, ∏ i, Y ω i ^ m i ∂P'))) (f : BoundedContinuousFunction (ι → ℝ) ℝ) :
    Tendsto (fun n => ∫ ω, ∫ ξ, f (X n ω ξ) ∂κ n ω ∂P n) atTop (𝓝 (∫ ω, f (Y ω) ∂P')) := by
  let K (n : ℕ) : ProbabilityTheory.Kernel (Ω n) (Ξ n) := ⟨κ n, hκ n⟩
  have hK (n : ℕ) : ProbabilityTheory.IsMarkovKernel (K n) := ⟨fun ω => inferInstanceAs
    (IsProbabilityMeasure (κ n ω))⟩
  have hXi (n : ℕ) (i : ι) (k : ℕ) :
      Integrable (fun p : Ω n × Ξ n => X n p.1 p.2 i ^ k) ((P n).compProd (K n)) :=
    .of_bound (by fun_prop) (C n ^ k) (.of_forall fun p => by
      rw [norm_pow, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hC n p.1 p.2 i) k)
  have key := tendstoInDistribution_of_tendsto_integral_prod_pow
    (P := fun n => (P n).compProd (K n)) (X := fun n p => X n p.1 p.2)
    (fun n => (hX n).aemeasurable) hY hXi hexp fun m => (h m).congr fun n =>
      (Measure.integral_compProd (integrable_prod_pow_of_integrable_pow univ
        (Y := fun i (p : Ω n × Ξ n) => X n p.1 p.2 i) (fun i _ => hXi n i) m)).symm
  have hlim := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 key.tendsto f
  simp only [Measure.coe_toProbabilityMeasure] at hlim
  rw [integral_map hY (by fun_prop)] at hlim
  refine hlim.congr fun n => ?_
  rw [integral_map (hX n).aemeasurable (by fun_prop)]
  exact Measure.integral_compProd (.of_bound (by fun_prop) ‖f‖ (.of_forall fun p =>
    f.norm_coe_le_norm _))

end MeasureTheory
