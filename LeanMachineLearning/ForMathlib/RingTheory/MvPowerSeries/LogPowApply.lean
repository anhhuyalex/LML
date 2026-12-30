/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.EigenvaluePerturbation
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

* Jinzheng Li, Yuqi Li, Yidi Qi, Hao-Yu Sun, *Differential transcendence and non-holonomicity of the
  three-dimensional Ising model*, arXiv:2612.02396, the second half of the proof of Lemma A.2, which
  argues with analytic functions. The proof here is formal.
-/

public section

namespace MvPowerSeries

variable {σ ι K : Type*} [Finite σ] [Fintype ι] [DecidableEq ι] [CommRing K] [Algebra ℚ K]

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
such that `log ((T ^ N) i i)` and `log a + N • log μ` agree in degrees less than `N`, and `μ` is an
eigenvalue of `T` with an eigenvector `v i = 1`. -/
theorem exists_coeff_logOf_pow_apply {T : Matrix ι ι (MvPowerSeries σ K)} {i : ι}
    (hT : T.map (Ideal.Quotient.mk (Ideal.span (Set.range X))) = Matrix.single i i 1) :
    ∃ μ a : MvPowerSeries σ K, constantCoeff μ = 1 ∧ constantCoeff a = 1 ∧
      (∃ v : ι → MvPowerSeries σ K, v i = 1 ∧ T.mulVec v = μ • v) ∧
      ∀ (N : ℕ) (d : σ →₀ ℕ), d.degree < N →
        coeff d (logOf ((T ^ N) i i)) = coeff d (logOf a) + N • coeff d (logOf μ) := by
  obtain ⟨μ, a, hμ, ha, heig, hpow⟩ := Matrix.exists_pow_apply_sub_mem_pow hT
  have hμ1 : constantCoeff μ = 1 := by simpa [mem_span_range_X_iff, sub_eq_zero] using hμ
  have ha1 : constantCoeff a = 1 := by simpa [mem_span_range_X_iff, sub_eq_zero] using ha
  refine ⟨μ, a, hμ1, ha1, heig, fun N d hd ↦ ?_⟩
  have hN : N ≠ 0 := by lia
  have haμ : constantCoeff (a * μ ^ N) = 1 := by rw [map_mul, map_pow, ha1, hμ1, one_pow, mul_one]
  have hTN : constantCoeff ((T ^ N) i i) = 1 := by
    have h := mem_span_range_X_iff.1 (Ideal.pow_le_self hN (hpow N hN))
    rwa [map_sub, haμ, sub_eq_zero] at h
  rw [coeff_logOf_eq_of_sub_mem_pow hTN haμ (hpow N hN) hd,
    logOf_mul ha1 (by rw [map_pow, hμ1, one_pow]), logOf_pow hμ1, map_add, map_nsmul]

omit [Fintype ι] [DecidableEq ι] [Algebra ℚ K] in
/-- **The vacuum eigenvalue is unique**: if `T` is the projector on the state `i` modulo the
variables, two eigenvectors with `i`th component one and unit eigenvalues have the same
eigenvalue. -/
theorem eq_of_mulVec_eq_smul_of_map_eq_single [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι (MvPowerSeries σ K)} {i : ι}
    (hT : T.map (Ideal.Quotient.mk (Ideal.span (Set.range X))) = Matrix.single i i 1)
    {lam mu : MvPowerSeries σ K} {v w : ι → MvPowerSeries σ K} (hlam : IsUnit lam)
    (hmu : IsUnit mu) (hv : T.mulVec v = lam • v) (hvi : v i = 1) (hw : T.mulVec w = mu • w)
    (hwi : w i = 1) : lam = mu := by
  have hI (s t : ι) (h : s ≠ i ∨ t ≠ i) : T s t ∈ Ideal.span (Set.range X) := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Matrix.map_apply (f := Ideal.Quotient.mk _), hT]
    exact Matrix.single_apply_of_ne (h := fun hc ↦ h.elim (fun hs ↦ hs hc.1.symm)
      fun ht ↦ ht hc.2.symm) ..
  refine sub_eq_zero.1 (ext fun d ↦ ?_)
  have h := Matrix.eigenvalue_sub_mem_pow_of_isUnit hI hlam hmu hv hvi hw hwi (d.degree + 1)
  rw [map_zero]
  exact coeff_of_lt_order ((Nat.cast_lt.2 d.degree.lt_succ_self).trans_le
    (mem_pow_span_range_X_iff_le_order.1 h))

end MvPowerSeries
