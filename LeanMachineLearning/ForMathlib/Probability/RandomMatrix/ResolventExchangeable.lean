/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.ResolventBounds
import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.ResolventTraceIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Matrix.Resolvent.NormalizedTrace

/-!
# Exchangeability of the resolvent of a kernel-type random matrix

Let the entry `(a, b)` of a random matrix be `h a b (x a) (x b)` for independent inputs `x`. A
permutation of the indices that preserves the laws of the inputs and the kernel preserves the law of
the matrix, so the mean diagonal resolvent entries at `a` and `σ a` are equal. When the indices fall
into finitely many types, the mean normalized resolvent trace is therefore a weighted sum of one
entry per type. For the linear pencil of random features regression the types are the two blocks,
and the two entries are the unknowns of the self-consistent equations.

## Main results

* `ProbabilityTheory.integral_inv_kernel_sub_apply_perm`: the diagonal entries at `a` and `σ a`
  have the same mean.
* `ProbabilityTheory.integral_normalizedResolventTrace_kernel_eq_sum_types`: the mean trace is the
  weighted sum of one entry per type.

## References

* S. Mei and A. Montanari, *The generalization error of random features regression*,
  arXiv:1908.05355 (the linear pencil; the symmetry argument is standard).
-/

public section

open MeasureTheory Matrix

namespace ProbabilityTheory

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace α]

/-- A permutation of the indices preserving the input laws and the kernel preserves the mean of the
diagonal resolvent entries: the entry at `σ a` has the same mean as the entry at `a`. No
measurability or integrability is assumed. -/
theorem integral_inv_kernel_sub_apply_perm (ν : ι → Measure α) [∀ a, SigmaFinite (ν a)]
    (h : ι → ι → α → α → ℂ) (σ : Equiv.Perm ι) (hν : ∀ a, ν (σ a) = ν a)
    (hh : ∀ a b, h (σ a) (σ b) = h a b) (z : ℂ) (a : ι) :
    ∫ x, (Matrix.of (fun i j => h i j (x i) (x j)) - z • 1)⁻¹ (σ a) (σ a) ∂Measure.pi ν =
      ∫ x, (Matrix.of (fun i j => h i j (x i) (x j)) - z • 1)⁻¹ a a ∂Measure.pi ν := by
  set e := MeasurableEquiv.piCongrLeft (fun _ : ι => α) σ.symm
  have hlaw : (fun i => ν (σ.symm i)) = ν := funext fun i => by
    rw [← hν (σ.symm i), σ.apply_symm_apply]
  have he : MeasurePreserving e (Measure.pi ν) (Measure.pi ν) := by
    have := measurePreserving_piCongrLeft (α := fun _ : ι => α) ν σ.symm
    rwa [hlaw] at this
  have hex (x : ι → α) (i : ι) : e x i = x (σ i) := by
    have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ι => α) σ.symm x (σ i)
    rwa [σ.symm_apply_apply] at this
  have hmat (x : ι → α) : Matrix.of (fun i j => h i j (e x i) (e x j)) - z • 1 =
      (Matrix.of (fun i j => h i j (x i) (x j)) - z • 1).submatrix σ σ := by
    ext i j
    simp [hex, ← hh i j, Matrix.one_apply, σ.injective.eq_iff]
  rw [← he.integral_comp' fun x => (Matrix.of (fun i j => h i j (x i) (x j)) - z • 1)⁻¹ a a]
  simp [hmat, Matrix.inv_submatrix_equiv]

/-- **The mean resolvent trace of a kernel-type matrix with finitely many types.** Let index `a`
have type `c a`, let its input have law `μ (c a)`, and let the kernel depend only on the types,
with `D` on the diagonal and `K` off it. Then the mean normalized resolvent trace is the sum over
types `t` of the proportion of indices of type `t` times the mean diagonal entry at one of them. -/
theorem integral_normalizedResolventTrace_kernel_eq_sum_types {τ : Type*} [Fintype τ]
    [DecidableEq τ] (c : ι → τ) (rep : τ → ι) (hrep : ∀ a, c (rep (c a)) = c a)
    (μ : τ → Measure α) [∀ t, IsProbabilityMeasure (μ t)]
    {D : τ → α → ℂ} (hD : ∀ t, Measurable (D t))
    {K : τ → τ → α → α → ℂ} (hK : ∀ s t, Measurable fun p : α × α => K s t p.1 p.2)
    (hH : ∀ x : ι → α, (Matrix.of fun a b =>
      if a = b then D (c a) (x a) else K (c a) (c b) (x a) (x b)).IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) :
    ∫ x, (Matrix.of fun a b => if a = b then D (c a) (x a) else
        K (c a) (c b) (x a) (x b)).normalizedResolventTrace z ∂Measure.pi (fun a => μ (c a)) =
      (Fintype.card ι : ℂ)⁻¹ * ∑ t, (Finset.univ.filter fun a => c a = t).card *
        ∫ x, (Matrix.of (fun a b => if a = b then D (c a) (x a) else
          K (c a) (c b) (x a) (x b)) - z • 1)⁻¹ (rep t) (rep t) ∂Measure.pi (fun a => μ (c a)) := by
  set H : (ι → α) → Matrix ι ι ℂ := fun x => Matrix.of fun a b =>
    if a = b then D (c a) (x a) else K (c a) (c b) (x a) (x b) with hHdef
  have hmeas : Measurable fun x => H x - z • 1 := Measurable.of_eval_matrix _ fun a b => by
    simp only [hHdef, Matrix.sub_apply, Matrix.of_apply]
    refine Measurable.sub_const ?_ _
    by_cases hab : a = b
    · simp only [ite_eq_left hab]
      exact (hD (c a)).comp (measurable_pi_apply a)
    · simp only [ite_eq_right hab]
      have hpair : Measurable fun x : ι → α => (x a, x b) :=
        Measurable.prodMk (measurable_pi_apply a) (measurable_pi_apply b)
      exact Measurable.comp (hK (c a) (c b)) hpair
  have hint (a : ι) : Integrable (fun x => (H x - z • 1)⁻¹ a a) (Measure.pi fun a => μ (c a)) :=
    Integrable.of_bound
      ((TauCeti.measurable_matrix_inv.comp hmeas).eval_matrix).aestronglyMeasurable |z.im|⁻¹
      (.of_forall fun x => (hH x).norm_inv_apply_le hz a a)
  have hrepa (a : ι) : ∫ x, (H x - z • 1)⁻¹ a a ∂Measure.pi (fun a => μ (c a)) =
      ∫ x, (H x - z • 1)⁻¹ (rep (c a)) (rep (c a)) ∂Measure.pi (fun a => μ (c a)) := by
    have hc (i : ι) : c (Equiv.swap a (rep (c a)) i) = c i := by
      rw [Equiv.swap_apply_def]
      split_ifs with h1 h2
      · rw [h1, hrep]
      · rw [h2, hrep]
      · rfl
    have := integral_inv_kernel_sub_apply_perm (fun i => μ (c i))
      (fun i j x y => if i = j then D (c i) x else K (c i) (c j) x y)
      (Equiv.swap a (rep (c a))) (fun i => by rw [hc])
      (fun i j => by simp only [hc, (Equiv.injective _).eq_iff]) z a
    rw [Equiv.swap_apply_left] at this
    exact this.symm
  simp only [Matrix.normalizedResolventTrace_def, Matrix.trace, Matrix.diag_apply]
  rw [integral_const_mul, integral_finsetSum _ fun a _ => hint a,
    Finset.sum_congr rfl fun a _ => hrepa a,
    ← Finset.sum_fiberwise' Finset.univ c fun t => ∫ x, (H x - z • 1)⁻¹ (rep t) (rep t)
      ∂Measure.pi (fun a => μ (c a))]
  simp only [Finset.sum_const, nsmul_eq_mul]
  rfl

end ProbabilityTheory
