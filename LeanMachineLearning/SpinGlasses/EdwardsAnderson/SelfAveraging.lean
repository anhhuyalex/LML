/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.EdwardsAnderson.FreeEnergy
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import LeanMachineLearning.SpinGlasses.EdwardsAnderson.Fluctuations
import TauCeti.Probability.Moments.Variance

/-!
# The free energy of the Edwards–Anderson model does not depend on the couplings in the limit

Let `G n` be finite graphs with independent couplings that have finite second moments. The variance
of the random free energy per spin is at most `t² Var g |E| / |V|²`. If these numbers are summable,
then the difference between the random free energy and its mean converges to `0` almost surely. The
couplings of different graphs may depend on each other: for example, they can be restrictions of one
family of couplings on an infinite graph.

## Main results

* `SpinGlasses.ae_tendsto_edwardsAnderson_sub`: the theorem for a sequence of graphs.
* `SpinGlasses.ae_tendsto_edwardsAnderson_of_tendsto`: the same if the mean converges.

## References

* P. Contucci, S. Graffi, *Monotonicity and thermodynamic limit for short range disordered models*,
  J. Stat. Phys. 115 (2004), arXiv:math-ph/0302013: almost sure convergence for Gaussian couplings.
-/

public section

open MeasureTheory ProbabilityTheory Real SimpleGraph Filter
open scoped Topology

namespace SpinGlasses

variable {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] {G : ∀ n, SimpleGraph (V n)}
  [∀ n, Fintype (G n).edgeSet] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ}
  {X : ∀ n, (G n).edgeSet → Ω → ℝ}

/-- **The random free energy is close to its mean.** Let the couplings of every graph `G n` be
independent with the law `μ`, which has a finite second moment, and let `|E| / |V|²` be summable.
Then the random free energy per spin minus its mean converges to `0` almost surely. -/
theorem ae_tendsto_edwardsAnderson_sub (hμ : MemLp (fun x => x) 2 μ)
    (hX : ∀ n, iIndepFun (X n) P) (hXμ : ∀ n e, HasLaw (X n e) μ P)
    (hs : Summable fun n => ((G n).edgeFinset.card : ℝ) / (Fintype.card (V n) : ℝ) ^ 2) (t : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun n => -((Fintype.card (V n) : ℝ)⁻¹ * log (∑ x : V n → ℤˣ,
      exp (∑ e : (G n).edgeSet, X n e ω * (t * ((edgeCharacter e.val x : ℤ) : ℝ))))) -
        edwardsAndersonFreeEnergy (G n) μ t) atTop (𝓝 0) := by
  have := (hX 0).isProbabilityMeasure
  have hlaw (n : ℕ) : HasLaw (fun ω e => X n e ω) (Measure.pi fun _ => μ) P :=
    (hX n).hasLaw_pi (hXμ n)
  let L (n : ℕ) (g : (G n).edgeSet → ℝ) : ℝ := log (∑ x : V n → ℤˣ,
    exp (∑ e : (G n).edgeSet, g e * (t * ((edgeCharacter e.val x : ℤ) : ℝ))))
  have hLm (n : ℕ) : Measurable (L n) := by fun_prop
  have hv (n : ℕ) : MemLp (fun ω => L n fun e => X n e ω) 2 P ∧
      Var[fun ω => L n fun e => X n e ω; P] ≤
        (G n).edgeFinset.card * (t ^ 2 * Var[fun x => x; μ]) := by
    rcases isEmpty_or_nonempty (G n).edgeSet with he | ⟨⟨e⟩⟩
    · simp only [L, Finset.univ_eq_empty, Finset.sum_empty]
      refine ⟨memLp_const _, ?_⟩
      rw [variance_congr (Y := fun _ => log (∑ _x : V n → ℤˣ, exp 0)) .rfl, ← covariance_self
        aemeasurable_const, covariance_const_left]
      positivity
    · have : IsProbabilityMeasure μ := (hXμ n e).isProbabilityMeasure_iff.1 inferInstance
      have h := memLp_and_variance_log_sum_exp_edgeCharacter_le (G := G n) hμ t
      refine ⟨(hlaw n).memLp_comp h.1, le_of_eq_of_le ?_ h.2⟩
      rw [← (hlaw n).map_eq, variance_map (hLm n).aemeasurable (hlaw n).aemeasurable]
      rfl
  have h := TauCeti.Probability.ae_tendsto_sub_integral_of_summable_variance
    (X := fun n ω => -((Fintype.card (V n) : ℝ)⁻¹ * L n fun e => X n e ω)) (P := P)
    (fun n => ((hv n).1.const_mul _).neg) ?_
  · filter_upwards [h] with ω hω
    refine hω.congr fun n => ?_
    rw [integral_neg, integral_const_mul, edwardsAndersonFreeEnergy_eq_integral (hX n) (hXμ n)]
  · refine .of_nonneg_of_le (fun n => variance_nonneg _ _) (fun n => ?_)
      (hs.mul_right (t ^ 2 * Var[fun x => x; μ]))
    rw [variance_fun_neg, variance_const_mul]
    rw [div_mul_eq_mul_div, inv_pow, ← div_eq_inv_mul]
    gcongr
    exact (hv n).2

/-- **Almost sure convergence of the free energy.** If, in addition, the mean free energy per spin
converges to `F`, then the random free energy per spin converges to `F` almost surely. -/
theorem ae_tendsto_edwardsAnderson_of_tendsto (hμ : MemLp (fun x => x) 2 μ)
    (hX : ∀ n, iIndepFun (X n) P) (hXμ : ∀ n e, HasLaw (X n e) μ P)
    (hs : Summable fun n => ((G n).edgeFinset.card : ℝ) / (Fintype.card (V n) : ℝ) ^ 2) {t F : ℝ}
    (hF : Tendsto (fun n => edwardsAndersonFreeEnergy (G n) μ t) atTop (𝓝 F)) :
    ∀ᵐ ω ∂P, Tendsto (fun n => -((Fintype.card (V n) : ℝ)⁻¹ * log (∑ x : V n → ℤˣ,
      exp (∑ e : (G n).edgeSet, X n e ω * (t * ((edgeCharacter e.val x : ℤ) : ℝ)))))) atTop
        (𝓝 F) := by
  filter_upwards [ae_tendsto_edwardsAnderson_sub hμ hX hXμ hs t] with ω hω
  simpa using hω.add hF

end SpinGlasses
