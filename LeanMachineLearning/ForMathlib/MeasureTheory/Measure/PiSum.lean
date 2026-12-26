/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Topology.Algebra.InfiniteSum.PiProdENNReal
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Finite products of sums of measures, and of random measures

A finite product distributes over sums: the product over `j ∈ J` of the measures `∑ᵢ μ j i` is the
sum of the products `⨂ⱼ μ j (q j)` over all choices `q` of one index for every `j`
(`Measure.pi_sum`). Mathlib's `Measure.prod_sum` is the case of two factors. There are two
applications.

* The product of purely atomic measures is purely atomic (`Measure.pi_sum_smul_dirac`).
* The product of s-finite kernels depends measurably on the parameter, since each of them is a
  countable sum of finite kernels, and for finite measures it is enough to look at boxes.

## Main statements

* `MeasureTheory.Measure.pi_sum`, `MeasureTheory.Measure.pi_sum_smul_dirac`
* `MeasureTheory.Measure.pi_fintypeSum_smul`: finite weighted sums, the weights multiplying.
* `MeasureTheory.Measure.measurable_pi_family`: the product of finite measures is measurable in the
  parameter.
* `Measurable.lintegral_pi_kernel`, `MeasureTheory.Measure.measurable_pi_kernel`: the same for
  s-finite kernels with σ-finite values, with a joint integrand.
-/

@[expose] public section

open ProbabilityTheory
open scoped ENNReal NNReal

namespace MeasureTheory

variable {A J : Type*} [MeasurableSpace A] [Fintype J] {S : J → Type*}
  [∀ j, MeasurableSpace (S j)]

/-- **A finite product of measures distributes over sums.** The product over `j ∈ J` of the measures
`∑ᵢ μ j i` is `∑_q ⨂ⱼ μ j (q j)`, where `q` runs over the choices of one index for every `j`. The
index types need not be countable. -/
theorem Measure.pi_sum {ι : J → Type*} (μ : ∀ j, ι j → Measure (S j))
    [∀ j, SigmaFinite (Measure.sum (μ j))] :
    Measure.pi (fun j => Measure.sum (μ j)) =
      Measure.sum fun q : ∀ j, ι j => Measure.pi fun j => μ j (q j) := by
  have (j : J) (i : ι j) : SigmaFinite (μ j i) := sigmaFinite_of_le _ (Measure.le_sum (μ j) i)
  refine Measure.pi_eq fun s hs => ?_
  simp_rw [Measure.sum_apply _ (MeasurableSet.univ_pi hs), Measure.sum_apply _ (hs _),
    Measure.pi_pi]
  exact ENNReal.tsum_pi_prod fun j i => μ j i (s j)

/-- **Products of purely atomic measures.** The product over `j ∈ J` of the measures
`∑ᵢ c j i • δ_{X j i}` is `∑_q (∏ⱼ c j (q j)) • δ_{(X j (q j))ⱼ}`, where `q` runs over the choices
of one index for every `j`. Repeated points are allowed. -/
theorem Measure.pi_sum_smul_dirac {ι : J → Type*} (c : ∀ j, ι j → ℝ≥0∞) (X : ∀ j, ι j → S j)
    [∀ j, SigmaFinite (Measure.sum fun i => c j i • Measure.dirac (X j i))] :
    Measure.pi (fun j => Measure.sum fun i => c j i • Measure.dirac (X j i)) =
      Measure.sum fun q : ∀ j, ι j =>
        (∏ j, c j (q j)) • Measure.dirac fun j => X j (q j) := by
  have (j : J) (i : ι j) : SigmaFinite (c j i • Measure.dirac (X j i)) :=
    sigmaFinite_of_le _ (Measure.le_sum (fun i => c j i • Measure.dirac (X j i)) i)
  rw [Measure.pi_sum]
  refine congrArg _ (funext fun q => Measure.pi_eq fun s hs => ?_)
  simp only [smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Measure.dirac_apply' _ (MeasurableSet.univ_pi hs), Measure.dirac_apply' _ (hs _)]
  congr 1
  by_cases h : ∀ j, X j (q j) ∈ s j
  · simp [Set.indicator, h]
  · obtain ⟨j, hj⟩ := not_forall.1 h
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])]
    simp [Set.indicator, h]

/-- **Products of finite weighted sums.** The product over `j` of the measures `∑ i, c j i • ν j i`
is the sum, over all choices `x` of one summand for every `j`, of the products `⨂ⱼ ν j (x j)` with
weight `∏ j, c j (x j)`. -/
theorem Measure.pi_fintypeSum_smul [DecidableEq J] {κ : J → Type*} [∀ j, Fintype (κ j)]
    (c : ∀ j, κ j → ℝ≥0) (ν : ∀ j, κ j → Measure (S j)) [∀ j i, SigmaFinite (ν j i)] :
    Measure.pi (fun j => ∑ i, c j i • ν j i) =
      ∑ x : ∀ j, κ j, (∏ j, c j (x j)) • Measure.pi fun j => ν j (x j) := by
  rw [Measure.pi_finsetSum, Fintype.piFinset_univ]
  exact Finset.sum_congr rfl fun x _ => Measure.pi_smul _ _

/-- The finite product of a measurable family of finite measures, possibly on different spaces, is
measurable in the parameter. -/
theorem Measure.measurable_pi_family {ν : ∀ j, A → Measure (S j)} [∀ j a, IsFiniteMeasure (ν j a)]
    (hν : ∀ j, Measurable (ν j)) : Measurable fun a => Measure.pi fun j => ν j a := by
  have h (t : ∀ j, Set (S j)) (ht : ∀ j, MeasurableSet (t j)) :
      Measurable fun a => Measure.pi (fun j => ν j a) (Set.univ.pi t) := by
    simp_rw [Measure.pi_pi]
    exact Finset.measurable_prod _ fun j _ => (Measure.measurable_coe (ht j)).comp (hν j)
  refine Measurable.measure_of_isPiSystem generateFrom_pi.symm isPiSystem_pi ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    exact h t fun j => ht j (Set.mem_univ j)
  · simpa using h (fun _ => Set.univ) fun _ => MeasurableSet.univ

/-- **Integrals against a product of kernels are measurable in the parameter.** For s-finite kernels
`κ j` with σ-finite values and a jointly measurable `Φ ≥ 0`, the integral of `Φ (a, ·)` against
`⨂ⱼ κ j a` is a measurable function of `a`. -/
theorem _root_.Measurable.lintegral_pi_kernel (κ : ∀ j, Kernel A (S j))
    [∀ j, IsSFiniteKernel (κ j)] [∀ j a, SigmaFinite (κ j a)] {Φ : A × (∀ j, S j) → ℝ≥0∞}
    (hΦ : Measurable Φ) :
    Measurable fun a => ∫⁻ x, Φ (a, x) ∂Measure.pi fun j => κ j a := by
  have h (a : A) : Measure.pi (fun j => κ j a) =
      Measure.sum fun q : J → ℕ => Measure.pi fun j => (κ j).seq (q j) a := by
    have (j : J) : SigmaFinite (Measure.sum fun n => (κ j).seq n a) := by
      rw [Kernel.measure_sum_seq]; infer_instance
    rw [← Measure.pi_sum fun j n => (κ j).seq n a]
    simp_rw [Kernel.measure_sum_seq]
  simp only [h, lintegral_sum_measure]
  refine Measurable.tsum fun q => ?_
  let K : Kernel A (∀ j, S j) := ⟨fun a => Measure.pi fun j => (κ j).seq (q j) a,
    Measure.measurable_pi_family fun j => ((κ j).seq (q j)).measurable⟩
  have : IsFiniteKernel K := ⟨∏ j, ((κ j).seq (q j)).bound,
    ENNReal.prod_lt_top fun j _ => Kernel.bound_lt_top _, fun a => by
      refine (Measure.pi_univ _).trans_le ?_
      exact Finset.prod_le_prod fun j _ => Kernel.measure_le_bound _ a _⟩
  exact hΦ.lintegral_kernel_prod_right' (κ := K)

/-- The finite product of s-finite kernels with σ-finite values is measurable in the parameter. -/
theorem Measure.measurable_pi_kernel (κ : ∀ j, Kernel A (S j)) [∀ j, IsSFiniteKernel (κ j)]
    [∀ j a, SigmaFinite (κ j a)] : Measurable fun a => Measure.pi fun j => κ j a :=
  Measure.measurable_of_measurable_coe _ fun s hs => by
    simpa [lintegral_indicator_one hs] using Measurable.lintegral_pi_kernel κ
      (Φ := fun p => s.indicator 1 p.2) ((measurable_one.indicator hs).comp measurable_snd)

end MeasureTheory
