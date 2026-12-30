/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.DominantEigenvalue
public import TauCeti.RingTheory.MvPowerSeries.Log
public import Mathlib.RingTheory.AdicCompletion.Completeness
import TauCeti.RingTheory.MvPowerSeries.Ideal.Basic

/-!
# The logarithm of a transfer matrix element is affine in the length

Let `T` be a matrix of multivariate power series which is the projector on one state `i` modulo the
variables. The coefficient of `log ((T ^ N) i i)` at a monomial of degree less than `N` is affine in
`N`, and its slope is the coefficient of the logarithm of the dominant eigenvalue of `T`. This is
how
the free energy per length of a finite cross section is read from its transfer matrix, with formal
power series throughout.

## Main results

* `MvPowerSeries.coeff_logOf_eq_of_sub_mem_pow`: a congruence modulo a power of the variables
  passes to the logarithms.
* `MvPowerSeries.exists_coeff_logOf_pow_apply`: the affine dependence on `N`.

## References

* Zhiyuan Li, Peijun Li, Kuo Qi, Wenli Sun, *Geometry and formal convergence of the
  three-dimensional Ising free-energy*, arXiv:2612.02396, the second half of the proof of
  Lemma A.2, which argues with analytic functions. The proof here is formal.
-/

public section

namespace MvPowerSeries

variable {σ ι K : Type*} [Finite σ] [Fintype ι] [DecidableEq ι] [CommRing K] [Algebra ℚ K]

omit [Finite σ] [Algebra ℚ K] in
/-- A series congruent to one modulo the variables has constant coefficient one. -/
private lemma constantCoeff_eq_one_of_sub_one_mem {f : MvPowerSeries σ K}
    (h : f - 1 ∈ Ideal.span (Set.range X)) : constantCoeff f = 1 := by
  have hle : Ideal.span (Set.range (X : σ → MvPowerSeries σ K)) ≤ RingHom.ker constantCoeff :=
    Ideal.span_le.2 (Set.range_subset_iff.2 fun s ↦ constantCoeff_X s)
  simpa [sub_eq_zero] using hle h

/-- Series which agree modulo the `N`-th power of the ideal of the variables have logarithms with
the same coefficients in degrees less than `N`. -/
theorem coeff_logOf_eq_of_sub_mem_pow {f g : MvPowerSeries σ K} (hf : constantCoeff f = 1)
    (hg : constantCoeff g = 1) {N : ℕ} (h : f - g ∈ Ideal.span (Set.range X) ^ N) {d : σ →₀ ℕ}
    (hd : d.degree < N) : coeff d (logOf f) = coeff d (logOf g) := by
  rw [logOf_def, logOf_def, PowerSeries.coeff_subst (.of_constantCoeff_zero (by simp [hf])),
    PowerSeries.coeff_subst (.of_constantCoeff_zero (by simp [hg]))]
  refine finsum_congr fun k ↦ congrArg _ (sub_eq_zero.1 ?_)
  have hk : (f - 1) ^ k - (g - 1) ^ k ∈ Ideal.span (Set.range X) ^ N :=
    Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow _ _ k) (by rwa [sub_sub_sub_cancel_right])
  rw [← map_sub]
  exact coeff_of_lt_order ((Nat.cast_lt.2 hd).trans_le (mem_pow_span_range_X_iff_le_order.1 hk))

/-- **The logarithm of a transfer matrix element is affine in the length.** If `T` is the projector
on the state `i` modulo the variables, there are series `μ` and `a` with constant coefficient one
such that `log ((T ^ N) i i)` and `log a + N • log μ` agree in degrees less than `N`. -/
theorem exists_coeff_logOf_pow_apply {T : Matrix ι ι (MvPowerSeries σ K)} {i : ι}
    (hT : T.map (Ideal.Quotient.mk (Ideal.span (Set.range X))) = Matrix.single i i 1) :
    ∃ μ a : MvPowerSeries σ K, constantCoeff μ = 1 ∧ constantCoeff a = 1 ∧
      ∀ (N : ℕ) (d : σ →₀ ℕ), d.degree < N →
        coeff d (logOf ((T ^ N) i i)) = coeff d (logOf a) + N • coeff d (logOf μ) := by
  obtain ⟨μ, a, hμ, ha, hpow⟩ := Matrix.exists_pow_apply_sub_mem_pow hT
  have hμ1 := constantCoeff_eq_one_of_sub_one_mem hμ
  have ha1 := constantCoeff_eq_one_of_sub_one_mem ha
  refine ⟨μ, a, hμ1, ha1, fun N d hd ↦ ?_⟩
  have hN : N ≠ 0 := by lia
  have haμ : constantCoeff (a * μ ^ N) = 1 := by rw [map_mul, map_pow, ha1, hμ1, one_pow, mul_one]
  have hTN : constantCoeff ((T ^ N) i i) = 1 := by
    have hle : Ideal.span (Set.range (X : σ → MvPowerSeries σ K)) ≤ RingHom.ker constantCoeff :=
      Ideal.span_le.2 (Set.range_subset_iff.2 fun s ↦ constantCoeff_X s)
    have h := hle (Ideal.pow_le_self hN (hpow N hN))
    rwa [RingHom.mem_ker, map_sub, haμ, sub_eq_zero] at h
  rw [coeff_logOf_eq_of_sub_mem_pow hTN haμ (hpow N hN) hd,
    logOf_mul ha1 (by rw [map_pow, hμ1, one_pow]), logOf_pow hμ1, map_add, map_nsmul]

end MvPowerSeries
