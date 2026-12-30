/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.MarkovChain.EntropyDecay
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Kernel.Posterior
import LeanMachineLearning.ForMathlib.InformationTheory.KullbackLeibler.Entropy
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Probability.Kernel.Posterior
public import TauCeti.MeasureTheory.Integral.Entropy.Basic
public import TauCeti.Probability.MarkovChain.HeatSemigroup
import LeanMachineLearning.ForMathlib.Probability.MarkovChain.Hypercontractivity
import TauCeti.MeasureTheory.Integral.Entropy.Finite.Basic

/-!
# Decay of the relative entropy for finite Markov chains

Let `κ` be a Markov kernel on a finite space with invariant probability measure `π`, and let
`H_t = exp (t (P - 1))` be its continuous time semigroup. The adjoint of `P` in `L²(π)` is the
transition matrix of the time reversed kernel, which is Mathlib's `posterior` kernel `κ†π`. If the
law `ν` of the initial state has density `h` with respect to `π`, then the law `ν H_t` at time `t`
has density `H*_t h`, where `H*_t` is the semigroup of the reversed kernel.

Consequently the modified logarithmic Sobolev inequality `a Ent g ≤ ∫ g (log g - P log g) dπ` is
equivalent to the decay `D(ν H_t ‖ π) ≤ exp (-a t) D(ν ‖ π)` of the relative entropy, for all
initial laws `ν`. The chain does not have to be reversible.

## Main results

* `ProbabilityTheory.Kernel.Invariant.measureReal_mul_heatSemigroup_posterior`: the semigroup of the
  reversed kernel is the adjoint of the semigroup.
* `ProbabilityTheory.Kernel.Invariant.klDiv_eq_ofReal_entropy_heatSemigroup_posterior`: the relative
  entropy at time `t` is the entropy of `H*_t h`.
* `ProbabilityTheory.Kernel.Invariant.forall_mul_entropy_le_iff_klDiv_le`: the equivalence.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 3.17.
-/

open Filter Finset InformationTheory Matrix MeasureTheory
open Real (exp log)
open scoped ENNReal Topology

public section

namespace ProbabilityTheory.Kernel

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
  [Nonempty S] {κ : Kernel S S} {π : Measure S}

omit [Fintype S] [DecidableEq S] in
/-- The transition probabilities of the time reversed kernel: `π {y} κ* y {x} = π {x} κ x {y}`. -/
theorem Invariant.measureReal_mul_posterior [Finite S] [IsFiniteMeasure π] [IsFiniteKernel κ]
    (hπ : κ.Invariant π) (x y : S) :
    π.real {y} * ((κ†π) y).real {x} = π.real {x} * (κ x).real {y} := by
  have h := congrArg (fun ρ : Measure (S × S) ↦ ρ ({y} ×ˢ {x})) hπ.compProd_posterior_eq_map_swap
  rw [Measure.map_apply measurable_swap
    ((measurableSet_singleton _).prod (measurableSet_singleton _)), Set.preimage_swap_prod] at h
  simp only [Measure.compProd_apply_prod (measurableSet_singleton _) (measurableSet_singleton _),
    lintegral_singleton] at h
  simpa only [ENNReal.toReal_mul, mul_comm, measureReal_def] using congrArg ENNReal.toReal h

open scoped Matrix.Norms.Operator in
/-- **The semigroup of the time reversed kernel is the adjoint of the semigroup:**
`π {y} H*_t y x = π {x} H_t x y`. -/
theorem Invariant.measureReal_mul_heatSemigroup_posterior [IsFiniteMeasure π] [IsMarkovKernel κ]
    (hπ : κ.Invariant π) (t : ℝ) (x y : S) :
    π.real {y} * (κ†π).heatSemigroup t y x = π.real {x} * κ.heatSemigroup t x y := by
  set D : Matrix S S ℝ := diagonal fun x ↦ π.real {x}
  have h1 : SemiconjBy D κ.transitionMatrix (κ†π).transitionMatrixᵀ := by
    ext x y
    rw [diagonal_mul, mul_diagonal, transpose_apply]
    rw [transitionMatrix_apply, transitionMatrix_apply, mul_comm _ (π.real {y}),
      hπ.measureReal_mul_posterior]
  have h2 : SemiconjBy D (t • (κ.transitionMatrix - 1)) (t • ((κ†π).transitionMatrix - 1))ᵀ := by
    simp only [SemiconjBy, transpose_smul, transpose_sub, transpose_one, mul_smul_comm,
      smul_mul_assoc, mul_sub, sub_mul, h1.eq, mul_one, one_mul]
  have h3 := congrFun (congrFun (h2.exp_right.eq.trans
    (congrArg (· * D) (Matrix.exp_transpose _))) x) y
  rw [diagonal_mul, mul_diagonal, transpose_apply] at h3
  rw [heatSemigroup_def, heatSemigroup_def]
  exact (mul_comm _ _).trans h3.symm

/-- The law at time `t` started from the density `h` has the density `H*_t h`. -/
theorem Invariant.vecMul_heatSemigroup_mul [IsFiniteMeasure π] [IsMarkovKernel κ]
    (hπ : κ.Invariant π) (t : ℝ) (h : S → ℝ) :
    (fun x ↦ π.real {x} * h x) ᵥ* κ.heatSemigroup t =
      fun y ↦ π.real {y} * ((κ†π).heatSemigroup t *ᵥ h) y := by
  funext y
  simp only [vecMul, mulVec, dotProduct, mul_sum]
  exact sum_congr rfl fun x _ ↦ by
    linear_combination (-h x) * hπ.measureReal_mul_heatSemigroup_posterior t x y

omit [DecidableEq S] in
/-- The dual form of the entropy production: `∫ (g - P* g) f dπ = ∫ g (f - P f) dπ`. -/
theorem Invariant.integral_sub_posterior_mulVec_mul [IsFiniteMeasure π] [IsMarkovKernel κ]
    (hπ : κ.Invariant π) (f g : S → ℝ) :
    ∫ x, (g x - ((κ†π).transitionMatrix *ᵥ g) x) * f x ∂π =
      ∫ x, g x * (f x - (κ.transitionMatrix *ᵥ f) x) ∂π := by
  have h1 : ∑ x, π.real {x} * ((κ†π).transitionMatrix *ᵥ g) x * f x =
      ∑ x, π.real {x} * g x * (κ.transitionMatrix *ᵥ f) x := by
    simp only [mulVec, dotProduct, mul_sum, sum_mul]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
    rw [transitionMatrix_apply, transitionMatrix_apply]
    linear_combination (g x * f y) * hπ.measureReal_mul_posterior x y
  rw [integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite,
    ← sub_eq_zero, ← sum_sub_distrib]
  rw [← sub_eq_zero, ← sum_sub_distrib] at h1
  rw [← neg_eq_zero, ← h1, ← sum_neg_distrib]
  exact sum_congr rfl fun x _ ↦ by
    simp only [smul_eq_mul]
    ring

omit [Fintype S] [DecidableEq S] [Nonempty S] in
/-- A finite measure whose point masses are `π {x} g x` has the density `g`. -/
private theorem eq_withDensity_of_measureReal_eq [Finite S] [IsFiniteMeasure π] {ν : Measure S}
    [IsFiniteMeasure ν] {g : S → ℝ} (hg : ∀ x, 0 ≤ g x)
    (h : ∀ x, ν.real {x} = π.real {x} * g x) :
    ν = π.withDensity fun x ↦ ENNReal.ofReal (g x) := by
  refine Measure.ext_of_singleton fun x ↦ ?_
  rw [withDensity_apply _ (measurableSet_singleton x), lintegral_singleton]
  rw [← ofReal_measureReal (μ := ν), h x, mul_comm, ENNReal.ofReal_mul (hg x)]
  rw [ofReal_measureReal]

omit [Fintype S] [DecidableEq S] [Nonempty S] in
/-- The point masses of the measure with density `g`. -/
private theorem measureReal_withDensity_singleton {g : S → ℝ} (hg : ∀ x, 0 ≤ g x) (x : S) :
    (π.withDensity fun x ↦ ENNReal.ofReal (g x)).real {x} = π.real {x} * g x := by
  rw [measureReal_def, withDensity_apply _ (measurableSet_singleton x), lintegral_singleton]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hg x), mul_comm, measureReal_def]

/-- **The relative entropy at time `t`** (van Handel, Problem 3.17(a)): if the initial law has the
density `h` with respect to `π`, then the relative entropy of the law at time `t` is the entropy of
`H*_t h`, where `H*_t` is the semigroup of the time reversed kernel. The law `ν'` at time `t` is
given by its point masses. -/
theorem Invariant.klDiv_eq_ofReal_entropy_heatSemigroup_posterior [IsProbabilityMeasure π]
    [IsMarkovKernel κ] (hπ : κ.Invariant π) {h : S → ℝ} (h0 : ∀ x, 0 ≤ h x)
    (h1 : ∫ x, h x ∂π = 1) {t : ℝ} (ht : 0 ≤ t) {ν' : Measure S} [IsFiniteMeasure ν']
    (hν' : (fun y ↦ ν'.real {y}) = (fun x ↦ π.real {x} * h x) ᵥ* κ.heatSemigroup t) :
    klDiv ν' π = ENNReal.ofReal (π.entropy ((κ†π).heatSemigroup t *ᵥ h)) := by
  have hpos (y : S) : 0 ≤ ((κ†π).heatSemigroup t *ᵥ h) y :=
    dotProduct_nonneg_of_nonneg (heatSemigroup_apply_nonneg _ ht y) h0
  rw [hπ.vecMul_heatSemigroup_mul] at hν'
  rw [eq_withDensity_of_measureReal_eq hpos (congrFun hν'),
    π.klDiv_withDensity_ofReal_eq_ofReal_entropy (ae_of_all _ hpos)
      (hπ.posterior.integral_heatSemigroup_mulVec t h ▸ h1) .of_finite]

omit [Fintype S] [DecidableEq S] [Nonempty S] in
/-- A probability measure on a finite space that is absolutely continuous with respect to `π` has a
density. -/
private theorem exists_density [Finite S] [IsFiniteMeasure π] {ν : Measure S}
    [IsProbabilityMeasure ν] (hac : ν ≪ π) :
    ∃ h : S → ℝ, (∀ x, 0 ≤ h x) ∧ ∫ x, h x ∂π = 1 ∧ ∀ x, ν.real {x} = π.real {x} * h x := by
  have := Fintype.ofFinite S
  set h : S → ℝ := fun x ↦ ν.real {x} / π.real {x} with hh
  have h0 (x : S) : 0 ≤ h x := by positivity
  have hν (x : S) : ν.real {x} = π.real {x} * h x := by
    by_cases hx : π.real {x} = 0
    · rw [hx, zero_mul]
      exact (measureReal_eq_zero_iff).2 (hac ((measureReal_eq_zero_iff).1 hx))
    · rw [hh, mul_div_cancel₀ _ hx]
  have h1 : ∫ x, h x ∂π = 1 := by
    simp only [integral_fintype Integrable.of_finite, smul_eq_mul, ← hν]
    rw [sum_measureReal_singleton, coe_univ, probReal_univ]
  exact ⟨h, h0, h1, hν⟩

/-- If the entropy decays along the semigroup of the reversed kernel, then the relative entropy
decays along the semigroup. -/
private theorem Invariant.klDiv_le_of_forall_entropy_le [IsProbabilityMeasure π] [IsMarkovKernel κ]
    (hπ : κ.Invariant π) {a t : ℝ} (ht : 0 ≤ t)
    (H : ∀ g : S → ℝ, (∀ x, 0 < g x) →
      π.entropy ((κ†π).heatSemigroup t *ᵥ g) ≤ exp (-(a * t)) * π.entropy g)
    {ν ν' : Measure S} [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (hν' : (fun y ↦ ν'.real {y}) = (fun x ↦ ν.real {x}) ᵥ* κ.heatSemigroup t) :
    klDiv ν' π ≤ ENNReal.ofReal (exp (-(a * t))) * klDiv ν π := by
  by_cases hac : ν ≪ π
  swap
  · rw [klDiv_of_not_ac hac, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne']
    exact le_top
  -- The density of `ν` is approximated by positive functions.
  obtain ⟨h, h0, h1, hν⟩ := exists_density hac
  simp only [hν] at hν'
  rw [hπ.klDiv_eq_ofReal_entropy_heatSemigroup_posterior h0 h1 ht hν',
    eq_withDensity_of_measureReal_eq h0 hν,
    π.klDiv_withDensity_ofReal_eq_ofReal_entropy (ae_of_all _ h0) h1
      .of_finite, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hc : Tendsto (fun ε : ℝ ↦ fun x ↦ h x + ε) (𝓝[>] 0) (𝓝 h) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ ?_)
    simp
  refine le_of_tendsto_of_tendsto ((π.continuous_entropy_finite.comp
    (Continuous.matrix_mulVec continuous_const continuous_id)).tendsto h |>.comp hc)
    (((π.continuous_entropy_finite.tendsto h).comp hc).const_mul _) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact H _ (fun x ↦ add_pos_of_nonneg_of_pos (h0 x) hε)

/-- If the relative entropy decays along the semigroup, then the entropy decays along the semigroup
of the reversed kernel. -/
private theorem Invariant.entropy_le_of_forall_klDiv_le [IsProbabilityMeasure π] [IsMarkovKernel κ]
    (hπ : κ.Invariant π) {a t : ℝ} (ht : 0 ≤ t)
    (H : ∀ (ν ν' : Measure S) [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'],
      (fun y ↦ ν'.real {y}) = (fun x ↦ ν.real {x}) ᵥ* κ.heatSemigroup t →
        klDiv ν' π ≤ ENNReal.ofReal (exp (-(a * t))) * klDiv ν π)
    {g : S → ℝ} (hg : ∀ x, 0 < g x) :
    π.entropy ((κ†π).heatSemigroup t *ᵥ g) ≤ exp (-(a * t)) * π.entropy g := by
  -- Normalize `g` to a probability density.
  set m := ∫ x, g x ∂π with hm
  have hm0 : 0 < m := by
    refine (integral_pos_iff_support_of_nonneg (fun x ↦ (hg x).le) .of_finite).2 ?_
    rw [Set.eq_univ_of_forall (s := Function.support g) fun x ↦ (hg x).ne', measure_univ]
    exact one_pos
  set ρ := (κ†π).heatSemigroup t *ᵥ fun x ↦ m⁻¹ * g x with hρ
  have h0 (x : S) : 0 ≤ m⁻¹ * g x := mul_nonneg (inv_pos.2 hm0).le (hg x).le
  have h1 : ∫ x, m⁻¹ * g x ∂π = 1 := by rw [integral_const_mul, ← hm, inv_mul_cancel₀ hm0.ne']
  have hρ0 (x : S) : 0 ≤ ρ x :=
    dotProduct_nonneg_of_nonneg (heatSemigroup_apply_nonneg _ ht x) h0
  have hρ1 : ∫ x, ρ x ∂π = 1 := (hπ.posterior.integral_heatSemigroup_mulVec t _).trans h1
  have := TauCeti.MeasureTheory.isProbabilityMeasure_withDensity_ofReal (μ := π)
    (ae_of_all _ h0) h1
  have := TauCeti.MeasureTheory.isProbabilityMeasure_withDensity_ofReal (μ := π)
    (ae_of_all _ hρ0) hρ1
  have h2 := H _ _ (((funext fun y ↦ measureReal_withDensity_singleton hρ0 y).trans
    (hπ.vecMul_heatSemigroup_mul t _).symm).trans (congrArg (· ᵥ* κ.heatSemigroup t)
      (funext fun x ↦ (measureReal_withDensity_singleton h0 x).symm)))
  rw [π.klDiv_withDensity_ofReal_eq_ofReal_entropy (ae_of_all _ hρ0) hρ1 .of_finite,
    π.klDiv_withDensity_ofReal_eq_ofReal_entropy (ae_of_all _ h0) h1 .of_finite,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (Real.exp_pos _).le
        (π.entropy_nonneg (ae_of_all _ h0) .of_finite .of_finite))] at h2
  have h3 : ρ = fun x ↦ m⁻¹ * ((κ†π).heatSemigroup t *ᵥ g) x :=
    mulVec_smul ((κ†π).heatSemigroup t) m⁻¹ g
  rw [h3, π.entropy_const_mul _ _ .of_finite .of_finite,
    π.entropy_const_mul _ _ .of_finite .of_finite, mul_left_comm] at h2
  exact le_of_mul_le_mul_left h2 (inv_pos.2 hm0)

/-- **Exponential decay of the relative entropy** (van Handel, Problem 3.17(b)): the modified
logarithmic Sobolev inequality `a Ent g ≤ ∫ g (log g - P log g) dπ` holds for all positive `g` if
and only if `D(ν H_t ‖ π) ≤ exp (-a t) D(ν ‖ π)` for all probability measures `ν` and all times
`t ≥ 0`. The measure `ν' = ν H_t` is given by its point masses. The invariant measure `π` does not
have to be reversible. -/
theorem Invariant.forall_mul_entropy_le_iff_klDiv_le [IsProbabilityMeasure π] [IsMarkovKernel κ]
    (hπ : κ.Invariant π) {a : ℝ} :
    (∀ g : S → ℝ, (∀ x, 0 < g x) → a * π.entropy g ≤
        ∫ x, g x * (log (g x) - (κ.transitionMatrix *ᵥ fun y ↦ log (g y)) x) ∂π) ↔
      ∀ (ν ν' : Measure S) [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'] (t : ℝ), 0 ≤ t →
        (fun y ↦ ν'.real {y}) = (fun x ↦ ν.real {x}) ᵥ* κ.heatSemigroup t →
          klDiv ν' π ≤ ENNReal.ofReal (exp (-(a * t))) * klDiv ν π := by
  have key := hπ.posterior.forall_mul_entropy_le_iff_entropy_heatSemigroup_mulVec_le (a := a)
  simp only [hπ.integral_sub_posterior_mulVec_mul] at key
  rw [key]
  exact ⟨fun H _ _ _ _ t ht ↦ hπ.klDiv_le_of_forall_entropy_le ht fun g hg ↦ H g hg t ht,
    fun H _ hg t ht ↦ hπ.entropy_le_of_forall_klDiv_le ht (fun ν ν' _ _ ↦ H ν ν' t ht) hg⟩

end ProbabilityTheory.Kernel

end
