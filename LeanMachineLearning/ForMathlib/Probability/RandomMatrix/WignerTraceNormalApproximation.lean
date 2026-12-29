/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.GaussianTraceNormalApproximation
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.Sym2Sum
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.MonomialVariance
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.LinearAlgebra.Matrix.Trace.Pow
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.Normed.Module.RademacherSum.Kahane
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

/-!
# The central limit theorem for eigenvalue statistics of Gaussian Wigner matrices

Let `X` be the symmetric `N × N` matrix with entries `s e * g e / √N`, where the `g e` are
independent standard Gaussian variables indexed by the unordered pairs `e = s(i, j)`. For `s = 1`
all entries have variance `1 / N`; for `s e = √2` on the diagonal and `1` elsewhere, `X` belongs to
the Gaussian orthogonal ensemble.

The linear statistic `tr p(X)`, which is the sum of `p` over the eigenvalues, satisfies a central
limit theorem without a normalization by `√N`: its fluctuations are of order one and, after
standardization, its law is at distance `O(1 / N)` from the normal law.

## Main results

* `ProbabilityTheory.wassersteinEDist_map_standardize_trace_aeval_wigner_le`: the bound in terms of
  the variance `V` of `tr p(X)`, of order `1 / (N V)`, for any polynomial `p`.
* `ProbabilityTheory.coeff_sq_mul_pow_le_variance_trace_aeval_wigner`: if `p` has nonnegative
  coefficients and `s ≥ c ≥ 0`, then `V ≥ (p.coeff k) ^ 2 * c ^ (2 * k)` for `k ≠ 0`.
* `ProbabilityTheory.exists_wassersteinEDist_trace_aeval_wigner_le`: the rate `C / N`, for
  polynomials with nonnegative coefficients, in particular for `p = X ^ q`.

## References

* S. Chatterjee, *Fluctuations of eigenvalues and second order Poincaré inequalities*, Probability
  Theory and Related Fields 143 (2009), 1–40.
* R. van Handel, *Probability in High Dimension*, Example 9.24 and Proposition 9.25. The lower bound
  for the variance there, `N (N - 1) ⋯ (N - q + 1) / N ^ q`, vanishes for `N < q`. The bound
  `V ≥ 1` proved here for `p = X ^ q` and `s = 1` uses all closed words and holds for all `N ≥ 1`.
-/

public section

open MeasureTheory Polynomial TauCeti Finset
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Gaussian Wigner matrix is a linear function of the Gaussian variables, and its Frobenius
norm is at most `S √2 / √N` times their Euclidean norm. -/
private lemma exists_linearMap_eq_wigner {s : Sym2 ι → ℝ} {S : ℝ≥0} (hs : ∀ e, |s e| ≤ S) :
    ∃ A : (Sym2 ι → ℝ) →ₗ[ℝ] Matrix ι ι ℝ,
      (∀ x, A x = Matrix.of fun i j => (√(Fintype.card ι))⁻¹ * (s s(i, j) * x s(i, j))) ∧
      ∀ x, (open scoped Matrix.Norms.Frobenius in ‖A x‖) ≤
        (S * NNReal.sqrt 2 : ℝ≥0) / √(Fintype.card ι) * √(∑ e, x e ^ 2) := by
  refine ⟨{
    toFun := fun x => Matrix.of fun i j => (√(Fintype.card ι))⁻¹ * (s s(i, j) * x s(i, j))
    map_add' := fun x y => by
      ext i j
      simp only [Matrix.of_apply, Matrix.add_apply, Pi.add_apply]
      ring
    map_smul' := fun r x => by
      ext i j
      simp only [Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      ring }, fun x => rfl, fun x => ?_⟩
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [Matrix.frobenius_norm_sq_eq_sum_norm_sq, mul_pow, Real.sq_sqrt (sum_nonneg fun _ _ =>
    sq_nonneg _)]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Real.norm_eq_abs, sq_abs]
  refine (Sym2.sum_sum_mk_le_two_mul_sum
    (f := fun e => ((√(Fintype.card ι))⁻¹ * (s e * x e)) ^ 2) fun e => sq_nonneg _).trans ?_
  have h (e : Sym2 ι) : (s e * x e) ^ 2 ≤ S ^ 2 * x e ^ 2 := by
    rw [mul_pow, ← sq_abs (s e)]
    gcongr
    exact hs e
  calc 2 * ∑ e, ((√(Fintype.card ι))⁻¹ * (s e * x e)) ^ 2
      ≤ 2 * ∑ e, ((√(Fintype.card ι))⁻¹) ^ 2 * ((S : ℝ) ^ 2 * x e ^ 2) := by
        simp only [mul_pow _ (s _ * x _)]
        gcongr with e
        exact h e
    _ = _ := by
        simp only [← mul_sum, NNReal.coe_mul, Real.coe_sqrt, NNReal.coe_ofNat, div_pow, mul_pow,
          Real.sq_sqrt zero_le_two, inv_pow]
        ring

/-- **Normal approximation of linear statistics of Gaussian Wigner matrices.** Let `X` be the
symmetric matrix with entries `s e * g e / √N`, for independent standard Gaussian `g e` and weights
with `|s e| ≤ S`. Let `V > 0` be the variance of `tr p(X)`, and let the coefficients of `q` dominate
the absolute values of those of `p`. The Wasserstein distance from the standardized law of
`tr p(X)` to `N(0, 1)` is at most `C / (N V)` with
`C = 6 √2 / √(2π) S³ q'' (L) q' (L)` and `L = 36 √2 κ S`, where `κ` is the Kahane–Khintchine
constant for the moments of orders `1` and `4 deg q`. -/
theorem wassersteinEDist_map_standardize_trace_aeval_wigner_le [Nonempty ι] {s : Sym2 ι → ℝ}
    {S : ℝ≥0} (hs : ∀ e, |s e| ≤ S) {p q : ℝ[X]} (hpq : ∀ k, ‖p.coeff k‖ ≤ q.coeff k) :
    let Z := fun x : Sym2 ι → ℝ =>
      (aeval (Matrix.of fun i j => (√(Fintype.card ι))⁻¹ * (s s(i, j) * x s(i, j))) p).trace
    let P := Measure.pi fun _ : Sym2 ι => gaussianReal 0 1
    Var[Z; P] ≠ 0 →
    wassersteinEDist 1 (P.map fun x => (√Var[Z; P])⁻¹ * (Z x - ∫ y, Z y ∂P)) (gaussianReal 0 1) ≤
      ENNReal.ofReal (6 * √2 / √(2 * Real.pi) * S ^ 3 *
        (derivative (derivative q)).eval (kahaneConst 1 (4 * q.natDegree) * (36 * √2 * S)) *
        (derivative q).eval (kahaneConst 1 (4 * q.natDegree) * (36 * √2 * S)) *
          (Fintype.card ι * Var[Z; P])⁻¹) := by
  obtain ⟨A, hA, hS⟩ := exists_linearMap_eq_wigner hs
  have h := wassersteinEDist_map_standardize_re_trace_aeval_pi_le hS hpq
  simp only [hA, RCLike.re_to_real] at h
  intro Z P hv
  refine (h hv).trans_eq (congrArg _ ?_)
  have h4 : (√2 : ℝ) ^ 3 = 2 * √2 := by rw [pow_succ, Real.sq_sqrt zero_le_two]
  have hL : 36 * ((S : ℝ) * √2) = 36 * √2 * S := by ring
  simp only [NNReal.coe_mul, Real.coe_sqrt, NNReal.coe_ofNat, hL, mul_pow, h4]
  ring

private lemma prod_comp_eq_prod_pow {κ : Type*} [Fintype κ] (x : Sym2 ι → ℝ) (g : κ → Sym2 ι) :
    ∏ t, x (g t) = ∏ e, x e ^ #{t | g t = e} := by
  simp only [← prod_fiberwise' univ g x, prod_const]

/-- The coefficient of the closed word `a` in the expansion of `tr p(X)`. The empty word, of length
`0`, carries the constant term `N p(0)`. -/
private noncomputable def wordCoeff (s : Sym2 ι → ℝ) (p : ℝ[X])
    (a : Σ k : Fin (p.natDegree + 1), Fin k → ι) : ℝ :=
  if (a.1 : ℕ) = 0 then p.coeff 0 * Fintype.card ι
  else p.coeff a.1 * ((√(Fintype.card ι))⁻¹ ^ (a.1 : ℕ) * ∏ t, s s(a.2 t, a.2 (finRotate a.1 t)))

private lemma trace_aeval_wigner_eq_sum (s : Sym2 ι → ℝ) (p : ℝ[X]) (x : Sym2 ι → ℝ) :
    (aeval (Matrix.of fun i j => (√(Fintype.card ι))⁻¹ * (s s(i, j) * x s(i, j))) p).trace =
      ∑ a : Σ k : Fin (p.natDegree + 1), Fin k → ι,
        wordCoeff s p a * ∏ e, x e ^ #{t | s(a.2 t, a.2 (finRotate a.1 t)) = e} := by
  rw [aeval_eq_sum_range, Matrix.trace_sum, Fintype.sum_sigma, sum_range]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.trace_smul]
  rcases eq_or_ne (j : ℕ) 0 with hj | hj
  · obtain rfl : j = 0 := Fin.ext hj
    have : IsEmpty (Fin ((0 : Fin (p.natDegree + 1)) : ℕ)) := inferInstanceAs (IsEmpty (Fin 0))
    have h0 (w : Fin ((0 : Fin (p.natDegree + 1)) : ℕ) → ι) (e : Sym2 ι) :
        #{t | s(w t, w (finRotate _ t)) = e} = 0 :=
      card_eq_zero.2 (filter_eq_empty_iff.2 fun t => (this.false t).elim)
    simp only [h0, pow_zero, prod_const_one, mul_one, wordCoeff, hj, ite_true, sum_const, card_univ]
    simp
  · simp only [Matrix.trace_pow_eq_sum_prod _ hj, wordCoeff, hj, ite_false, Matrix.of_apply,
      ← prod_comp_eq_prod_pow, smul_eq_mul, mul_sum, prod_mul_distrib, prod_const, card_univ,
      Fintype.card_fin, mul_assoc]

omit [DecidableEq ι] in
/-- The words of length `k` alone contribute at least `(p.coeff k) ^ 2 * c ^ (2 * k)` to the sum of
the squares of the coefficients. -/
private lemma coeff_sq_mul_pow_le_sum_wordCoeff_sq [Nonempty ι] {s : Sym2 ι → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hs : ∀ e, c ≤ s e) {p : ℝ[X]} (hp : ∀ k, 0 ≤ p.coeff k) {k : ℕ} (hk : k ≠ 0)
    (hkp : k < p.natDegree + 1) :
    p.coeff k ^ 2 * c ^ (2 * k) ≤ ∑ w : Fin k → ι, wordCoeff s p ⟨⟨k, hkp⟩, w⟩ ^ 2 := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h1 : ((√(Fintype.card ι : ℝ))⁻¹ ^ k) ^ 2 = ((Fintype.card ι : ℝ) ^ k)⁻¹ := by
    rw [pow_right_comm, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), inv_pow]
  calc p.coeff k ^ 2 * c ^ (2 * k) = ∑ _w : Fin k → ι,
        (p.coeff k * ((√(Fintype.card ι))⁻¹ ^ k * c ^ k)) ^ 2 := by
        simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, mul_pow,
          h1, Nat.cast_pow]
        field_simp
        ring
    _ ≤ _ := sum_le_sum fun w _ => ?_
  have h2 : c ^ k ≤ ∏ t, s s(w t, w (finRotate k t)) := by
    simpa using prod_le_prod₀ (s := univ) (fun _ _ => hc) fun t (_ : t ∈ univ) =>
      hs s(w t, w (finRotate k t))
  simp only [wordCoeff, hk, ite_false]
  exact pow_le_pow_left₀ (mul_nonneg (hp k) (by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) (hp k)) 2

/-- **A lower bound for the variance of a linear statistic.** If `p` has nonnegative coefficients
and the weights satisfy `s e ≥ c ≥ 0`, the variance of `tr p(X)` is at least
`(p.coeff k) ^ 2 * c ^ (2 * k)` for every `k ≠ 0`, in every dimension `N ≥ 1`. -/
theorem coeff_sq_mul_pow_le_variance_trace_aeval_wigner [Nonempty ι] {s : Sym2 ι → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hs : ∀ e, c ≤ s e) {p : ℝ[X]} (hp : ∀ k, 0 ≤ p.coeff k) {k : ℕ} (hk : k ≠ 0) :
    p.coeff k ^ 2 * c ^ (2 * k) ≤ Var[fun x : Sym2 ι → ℝ =>
      (aeval (Matrix.of fun i j => (√(Fintype.card ι))⁻¹ * (s s(i, j) * x s(i, j))) p).trace;
        Measure.pi fun _ => gaussianReal 0 1] := by
  rcases lt_or_ge p.natDegree k with hkp | hkp
  · rw [coeff_eq_zero_of_natDegree_lt hkp]
    simp
  have hC (a) : 0 ≤ wordCoeff s p a := by
    simp only [wordCoeff]
    split_ifs
    · exact mul_nonneg (hp 0) (Nat.cast_nonneg _)
    · exact mul_nonneg (hp _) (mul_nonneg (by positivity)
        (prod_nonneg fun t _ => hc.trans (hs _)))
  simp only [trace_aeval_wigner_eq_sum]
  refine le_trans ?_ (sum_sq_le_variance_sum_mul_prod_pow_pi_gaussianReal (fun a _ => hC a) _)
  rw [sum_filter, Fintype.sum_sigma]
  refine le_trans ?_ (single_le_sum (fun j _ => sum_nonneg fun w _ => ?_)
    (mem_univ (⟨k, Nat.lt_succ_of_le hkp⟩ : Fin (p.natDegree + 1))))
  · refine (coeff_sq_mul_pow_le_sum_wordCoeff_sq hc hs hp hk (Nat.lt_succ_of_le hkp)).trans_eq
      (sum_congr rfl fun w _ => (ite_eq_left fun h => ?_).symm)
    have := congrFun h s(w ⟨0, Nat.pos_of_ne_zero hk⟩, w (finRotate k ⟨0, Nat.pos_of_ne_zero hk⟩))
    simp only [Pi.zero_apply, card_eq_zero, filter_eq_empty_iff] at this
    exact this (mem_univ _) rfl
  · split_ifs
    exacts [sq_nonneg _, le_rfl]

/-- **The central limit theorem for eigenvalue statistics of Gaussian Wigner matrices, with rate
`1 / N`.** Let `p` be a nonconstant polynomial with nonnegative coefficients, for example `X ^ q`
with `q ≥ 1`, and let `0 < c ≤ S`. There is a constant `C` such that, for every `N ≥ 1` and all
weights `s` with values in `[c, S]`, the standardized law of `tr p(X)`, for the symmetric matrix `X`
with entries `s e * g e / √N`, is at Wasserstein distance at most `C / N` from `N(0, 1)`. -/
theorem exists_wassersteinEDist_trace_aeval_wigner_le {p : ℝ[X]} (hp : ∀ k, 0 ≤ p.coeff k)
    (hd : p.natDegree ≠ 0) {c : ℝ} (hc : 0 < c) (S : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] (s : Sym2 ι → ℝ),
      (∀ e, s e ∈ Set.Icc c S) →
      let Z := fun x : Sym2 ι → ℝ =>
        (aeval (Matrix.of fun i j => (√(Fintype.card ι))⁻¹ * (s s(i, j) * x s(i, j))) p).trace
      let P := Measure.pi fun _ : Sym2 ι => gaussianReal 0 1
      wassersteinEDist 1 (P.map fun x => (√Var[Z; P])⁻¹ * (Z x - ∫ y, Z y ∂P))
        (gaussianReal 0 1) ≤ C / Fintype.card ι := by
  lift c to ℝ≥0 using hc.le
  have hv : p.coeff p.natDegree ^ 2 * (c : ℝ) ^ (2 * p.natDegree) ≠ 0 := by
    have : p.coeff p.natDegree ≠ 0 := leadingCoeff_ne_zero.2 fun h => hd (by simp [h])
    positivity
  lift p.coeff p.natDegree ^ 2 * (c : ℝ) ^ (2 * p.natDegree) to ℝ≥0 using by positivity
    with v hv'
  obtain ⟨C, hC⟩ :=
    exists_wassersteinEDist_map_standardize_re_trace_aeval_pi_le ℝ p (S * NNReal.sqrt 2)
  refine ⟨C / v, ?_⟩
  intro ι _ _ _ s hs
  obtain ⟨A, hA, hS⟩ := exists_linearMap_eq_wigner (S := S)
    fun e => (abs_of_nonneg (hc.le.trans (hs e).1)).trans_le (hs e).2
  have hv0 : v ≠ 0 := NNReal.coe_ne_zero.1 hv
  have h := hC ι _ A v hS hv0
  simp only [hA, RCLike.re_to_real] at h
  refine (h (hv'.trans_le
    (coeff_sq_mul_pow_le_variance_trace_aeval_wigner hc.le (fun e => (hs e).1) hp hd))).trans_eq ?_
  rw [ENNReal.coe_div hv0]

end ProbabilityTheory
