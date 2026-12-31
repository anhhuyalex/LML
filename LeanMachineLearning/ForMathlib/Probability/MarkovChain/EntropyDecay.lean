/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.MarkovChain.Hypercontractivity
import LeanMachineLearning.ForMathlib.Analysis.Calculus.FunctionalInequalityDecay
import LeanMachineLearning.ForMathlib.Probability.Moments.EntropyExpSecondOrder
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import TauCeti.MeasureTheory.Integral.Entropy.Basic
public import TauCeti.Probability.MarkovChain.HeatSemigroup

/-!
# Decay of the entropy for finite Markov chains

For a Markov kernel `κ` on a finite state space with invariant measure `π` and the continuous time
semigroup `H_t = exp (t (P - 1))`, the derivative of `Ent (H_t g)` is minus the entropy production
`∫ (H_t g - P (H_t g)) log (H_t g) dπ`. Consequently the modified logarithmic Sobolev inequality
`a Ent g ≤ ∫ (g - P g) log g dπ` is equivalent to the decay `Ent (H_t g) ≤ exp (-a t) Ent g`,
without reversibility, and it implies the Poincaré inequality with constant `a / 2`. For a
reversible chain the entropy production is the Dirichlet form `E (log g, g)`.

## Main results

* `ProbabilityTheory.Kernel.Invariant.hasDerivAt_entropy_heatSemigroup_mulVec`: the derivative of
  the entropy.
* `ProbabilityTheory.Kernel.Invariant.forall_mul_entropy_le_iff_entropy_heatSemigroup_mulVec_le`:
  the modified logarithmic Sobolev inequality is equivalent to the decay of the entropy.
* `ProbabilityTheory.Kernel.Invariant.mul_entropy_le_of_entropyProduction_heatSemigroup_mulVec_le`:
  the decay of the entropy production gives the inequality, if the entropy tends to `0`.
* `ProbabilityTheory.Kernel.Invariant.half_mul_variance_le_dirichletForm_of_mul_entropy_le`: the
  modified logarithmic Sobolev inequality implies the Poincaré inequality.
* `ProbabilityTheory.Kernel.IsReversible.entropy_heatSemigroup_mulVec_le_of_logSobolev`: decay of
  the entropy from the logarithmic Sobolev inequality.

## References

* R. van Handel, *Probability in High Dimension*, Theorem 3.20 and Lemma 3.28.
-/

open Filter Finset Matrix MeasureTheory Set
open Real (exp log)
open scoped Topology

public section

namespace ProbabilityTheory.Kernel

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
  {κ : Kernel S S} {π : Measure S}

/-- **The derivative of the entropy along the semigroup** is minus the entropy production. -/
theorem Invariant.hasDerivAt_entropy_heatSemigroup_mulVec [IsFiniteMeasure π] (hπ : κ.Invariant π)
    {g : S → ℝ} (hg : ∀ x, 0 < g x) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => π.entropy (κ.heatSemigroup s *ᵥ g))
      (-∫ x, ((κ.heatSemigroup t *ᵥ g) x -
        (κ.transitionMatrix *ᵥ (κ.heatSemigroup t *ᵥ g)) x) *
          log ((κ.heatSemigroup t *ᵥ g) x) ∂π) t := by
  set h := κ.heatSemigroup t *ᵥ g with hh
  set Ph := κ.transitionMatrix *ᵥ h with hPh
  have hent (s : ℝ) : π.entropy (κ.heatSemigroup s *ᵥ g) =
      ∑ x, π.real {x} * ((κ.heatSemigroup s *ᵥ g) x * log ((κ.heatSemigroup s *ᵥ g) x)) -
        (∫ x, g x ∂π) * log (∫ x, g x ∂π) := by
    rw [Measure.entropy_def, hπ.integral_heatSemigroup_mulVec,
      integral_fintype Integrable.of_finite]
    simp only [smul_eq_mul]
  simp only [hent]
  have hd : HasDerivAt
      (fun s => ∑ x, π.real {x} * ((κ.heatSemigroup s *ᵥ g) x * log ((κ.heatSemigroup s *ᵥ g) x)))
      (∑ x, π.real {x} * ((log (h x) + 1) * (Ph x - h x))) t :=
    HasDerivAt.fun_sum fun x _ =>
      ((Real.hasDerivAt_mul_log
        (κ.heatSemigroup_mulVec_pos ht (fun y => (hg y).le) (hg x)).ne').comp t
        (hasDerivAt_pi.1 (κ.hasDerivAt_heatSemigroup_mulVec g t) x)).const_mul _
  refine (hd.sub_const _).congr_deriv ?_
  have hinv : ∑ x, π.real {x} * Ph x = ∑ x, π.real {x} * h x := by
    change (fun x => π.real {x}) ⬝ᵥ (κ.transitionMatrix *ᵥ h) = (fun x => π.real {x}) ⬝ᵥ h
    rw [dotProduct_mulVec, hπ.vecMul_transitionMatrix]
  rw [integral_fintype Integrable.of_finite, ← sub_eq_zero, sub_neg_eq_add, ← sum_add_distrib]
  rw [← sub_eq_zero.2 hinv, ← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by
    rw [smul_eq_mul]
    ring

/-- **Modified logarithmic Sobolev inequality and decay of the entropy** (van Handel,
Theorem 3.20): `a Ent g ≤ ∫ (g - P g) log g dπ` for all positive `g` if and only if
`Ent (H_t g) ≤ exp (-a t) Ent g` for all positive `g` and `t ≥ 0`. -/
theorem Invariant.forall_mul_entropy_le_iff_entropy_heatSemigroup_mulVec_le [IsFiniteMeasure π]
    (hπ : κ.Invariant π) {a : ℝ} :
    (∀ g : S → ℝ, (∀ x, 0 < g x) →
        a * π.entropy g ≤ ∫ x, (g x - (κ.transitionMatrix *ᵥ g) x) * log (g x) ∂π) ↔
      ∀ g : S → ℝ, (∀ x, 0 < g x) → ∀ t, 0 ≤ t →
        π.entropy (κ.heatSemigroup t *ᵥ g) ≤ exp (-(a * t)) * π.entropy g :=
  forall_mul_le_iff_forall_apply_flow_le_exp_mul (T := fun t g => κ.heatSemigroup t *ᵥ g)
    (s := {g : S → ℝ | ∀ x, 0 < g x}) (Φ := π.entropy)
    (I := fun g => ∫ x, (g x - (κ.transitionMatrix *ᵥ g) x) * log (g x) ∂π)
    (fun t ht _ hg x => κ.heatSemigroup_mulVec_pos ht (fun y => (hg y).le) (hg x))
    (fun g _ => by simp only [heatSemigroup_zero, one_mulVec])
    (fun _ hg _ ht => (hπ.hasDerivAt_entropy_heatSemigroup_mulVec hg ht).hasDerivWithinAt)

/-- **Decay of the entropy production gives the modified logarithmic Sobolev inequality** (van
Handel, Theorem 3.20), for a function whose entropy tends to `0` along the semigroup. -/
theorem Invariant.mul_entropy_le_of_entropyProduction_heatSemigroup_mulVec_le [IsFiniteMeasure π]
    (hπ : κ.Invariant π) {a : ℝ} (ha : 0 < a) {g : S → ℝ} (hg : ∀ x, 0 < g x)
    (h : ∀ t, 0 ≤ t → ∫ x, ((κ.heatSemigroup t *ᵥ g) x -
        (κ.transitionMatrix *ᵥ (κ.heatSemigroup t *ᵥ g)) x) *
          log ((κ.heatSemigroup t *ᵥ g) x) ∂π ≤
      exp (-(a * t)) * ∫ x, (g x - (κ.transitionMatrix *ᵥ g) x) * log (g x) ∂π)
    (hlim : Tendsto (fun t => π.entropy (κ.heatSemigroup t *ᵥ g)) atTop (𝓝 0)) :
    a * π.entropy g ≤ ∫ x, (g x - (κ.transitionMatrix *ᵥ g) x) * log (g x) ∂π := by
  have key := mul_sub_le_of_dissipation_flow_le_exp_mul (T := fun t g => κ.heatSemigroup t *ᵥ g)
    (x := g) (Φ := π.entropy)
    (I := fun g => ∫ x, (g x - (κ.transitionMatrix *ᵥ g) x) * log (g x) ∂π)
    (by simp only [heatSemigroup_zero, one_mulVec])
    (fun _ ht => (hπ.hasDerivAt_entropy_heatSemigroup_mulVec hg ht).hasDerivWithinAt) ha h hlim
  rwa [sub_zero] at key

variable [IsMarkovKernel κ]

omit [DecidableEq S] in
/-- **The modified logarithmic Sobolev inequality implies the Poincaré inequality** (van Handel,
Lemma 3.28): `a Ent g ≤ ∫ (g - P g) log g dπ` gives `(a / 2) Var f ≤ E f`. -/
theorem Invariant.half_mul_variance_le_dirichletForm_of_mul_entropy_le [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) {a : ℝ}
    (h : ∀ g : S → ℝ, (∀ x, 0 < g x) →
      a * π.entropy g ≤ ∫ x, (g x - (κ.transitionMatrix *ᵥ g) x) * log (g x) ∂π) (f : S → ℝ) :
    a / 2 * Var[f; π] ≤ κ.dirichletForm π f := by
  set e : ℝ → S → ℝ := fun s x => exp (s * f x) with he
  have hl : Tendsto (fun s => a * (π.entropy (e s) / s ^ 2)) (𝓝[≠] 0) (𝓝 (a / 2 * Var[f; π])) := by
    have h0 : (0 : ℝ) ∈ interior (integrableExpSet f π) := by
      rw [show integrableExpSet f π = univ from eq_univ_of_forall fun _ => Integrable.of_finite,
        interior_univ]
      exact mem_univ 0
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact (tendsto_entropy_exp_mul_div_sq h0).const_mul a
  have hr : Tendsto (fun s => ∑ x, π.real {x} *
      (slope (fun s => e s x - (κ.transitionMatrix *ᵥ e s) x) 0 s * f x)) (𝓝[≠] 0)
      (𝓝 (∑ x, π.real {x} * ((f x - (κ.transitionMatrix *ᵥ f) x) * f x))) := by
    refine tendsto_finsetSum _ fun x _ => (Tendsto.mul_const (f x) ?_).const_mul _
    have hex (y : S) : HasDerivAt (fun s => e s y) (f y) 0 := by
      simpa [he] using ((hasDerivAt_id (0 : ℝ)).mul_const (f y)).exp
    refine (((hex x).sub ?_).tendsto_slope)
    exact HasDerivAt.fun_sum fun y _ => (hex y).const_mul _
  have hE : ∑ x, π.real {x} * ((f x - (κ.transitionMatrix *ᵥ f) x) * f x) =
      κ.dirichletForm π f := by
    rw [hπ.dirichletForm_eq_sum_sub_sum_mulVec, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by ring
  refine hE ▸ le_of_tendsto_of_tendsto hl hr ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : s ≠ 0 := hs
  have h1 : (κ.transitionMatrix *ᵥ e 0) = e 0 := by
    have : e 0 = fun _ => 1 := funext fun x => by simp [he]
    rw [this]
    exact κ.transitionMatrix_mulVec_const 1
  have h2 := h (e s) fun x => Real.exp_pos _
  rw [integral_fintype Integrable.of_finite] at h2
  rw [← mul_div_assoc, div_le_iff₀ (by positivity), sum_mul]
  refine h2.trans_eq (sum_congr rfl fun x _ => ?_)
  simp only [smul_eq_mul, slope_def_field, congrFun h1 x, sub_self, sub_zero]
  simp only [he, Real.log_exp]
  field_simp

/-- **Decay of the entropy from the logarithmic Sobolev inequality:** for a reversible chain,
`c Ent (g²) ≤ E g` for all `g` gives `Ent (H_t g) ≤ exp (-4 c t) Ent g` for positive `g`. -/
theorem IsReversible.entropy_heatSemigroup_mulVec_le_of_logSobolev [IsFiniteMeasure π]
    (hπ : κ.IsReversible π) {c : ℝ}
    (hc : ∀ g : S → ℝ, c * π.entropy (fun x => g x ^ 2) ≤ κ.dirichletForm π g) {g : S → ℝ}
    (hg : ∀ x, 0 < g x) {t : ℝ} (ht : 0 ≤ t) :
    π.entropy (κ.heatSemigroup t *ᵥ g) ≤ exp (-(4 * c * t)) * π.entropy g := by
  refine hπ.invariant.forall_mul_entropy_le_iff_entropy_heatSemigroup_mulVec_le.1
    (fun f hf => ?_) g hg t ht
  refine (four_mul_mul_entropy_le_dirichletBilinForm_log hc hf).trans_eq ?_
  rw [dirichletBilinForm_comm, hπ.dirichletBilinForm_eq_sum_sub_sum_mulVec,
    ← sum_sub_distrib, integral_fintype Integrable.of_finite]
  exact sum_congr rfl fun x _ => by
    rw [smul_eq_mul]
    ring

end ProbabilityTheory.Kernel

end
