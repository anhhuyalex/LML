/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Asymptotics.SecondDifferenceExponent
import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.CayleyCluster
import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingCriticalSeries
import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingUniquenessField
import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingHighTemperature
import LeanMachineLearning.ForMathlib.Analysis.Polynomial.NewtonRecursion
import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingHighFieldSeries
import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.LeeYang
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExp
public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.NearestNeighbour
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.MomentSeries
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.RingTheory.PowerSeries.Derivative
public import TauCeti.LinearAlgebra.Matrix.Hankel.CompletelyMonotone
public import TauCeti.Probability.Gibbs.Ising.CriticalBeta
import LeanMachineLearning.ForMathlib.Combinatorics.ClusterDecomposition
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.CategoryTheory.Category.Basic

/-!
# Explicit coefficients of the high-field series of the nearest-neighbour Ising model

The `n`-th coefficient of the high-field series of the nearest-neighbour ferromagnet on `ℤ^ι` is
`4⁻ⁿ (C(2n, n) - 2 ∑_{m=1}^{n} C(2n, n+m) c m)`, where `c m` is the cluster coefficient of
`Ising.coeff_logDeriv_cayley_eq`: an explicit sum over subsets of the cube of side `2 m - 1`.
On a periodic lattice of side larger than `2 n`, the `n`-th moment of the Lee–Yang zeros already
equals this number.

## Main results

* `Ising.truncated_pressure_sub_mem_Icc`: the error of the truncated zero-field series.
* `Ising.abs_secondDifference_truncated_pressure_sub_le`: the error of the second differences.
* `Ising.exists_tendsto_logb_secondDifference_truncated_pressure`: the exponent of the second
  derivative of the pressure, if there is one, from the series.
* `Ising.exists_tendsto_threeTerm_truncated_pressure`: the three-term formula for that exponent.
* `Ising.tendsto_sInf_explicit_partialSum`: partial sums of the coefficients locate the critical
  inverse temperature.
* `Ising.sum_pow_zeros_cayley`: the moments of the Lee–Yang zeros of a large Cayley graph.
* `Ising.explicit_highField_series_nearestNeighbour`: the series with explicit coefficients.
* `Ising.exists_polynomial_highField_coefficient`: for isotropic coupling the `n`-th coefficient is
  `(1 - y)ⁿ` times a polynomial in `y = exp (-4 K)`.

## References

* J. Li, Y. Li, Y. Qi, H.-Y. Sun, *An exact solution to the three-dimensional Ising model: the
  arithmetic construction*, arXiv:2612.31314 (2026). The truncation error of the zero-field
  series is
  its Theorem 5.3, equation (5.23), and the bound on second differences is in its §8.2; both are
  stated there for isotropic coupling on the cubic lattice.
* T. D. Lee and C. N. Yang, Phys. Rev. 87 (1952), 410–419.
* For the cubic lattice with isotropic coupling and `y = exp (-4 K)`, the coefficient is
  `2 C_n(y) / 4ⁿ` for the polynomials `Cpoly` and `G m = -c m` defined in arXiv 2612.02396, and the
  independence of the volume is its theorem `C3`; see
  <https://github.com/DavetheSlayer/3d-ising-formalization-evidence>, commit 3c6e9293. The proofs
  here are independent of that development and cover every dimension and anisotropic couplings.
-/

public section

open Finset PowerSeries Filter Real TauCeti TauCeti.LatticeFieldTheory
open scoped Topology ComplexConjugate

namespace Ising

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The cube `[-m, m]^ι`. -/
local notation "B " m:max => Fintype.piFinset fun _ : ι ↦ Icc (-((m : ℕ) : ℤ)) ((m : ℕ) : ℤ)

/-- The partition polynomial of the sites `W` with the set weight `w`. -/
local notation "E[" w ", " W "]" =>
  ∑ S ∈ Finset.powerset W, PowerSeries.monomial (Finset.card S) (w S)

/-- The `m`-th coefficient of the logarithmic derivative of the partition polynomial. -/
local notation "H[" w ", " m ", " W "]" =>
  coeff m (X * d⁄dX (E[w, W] : ℝ⟦X⟧) * (E[w, W] : ℝ⟦X⟧)⁻¹)

/-- The Möbius transform of a set function. -/
local notation "μ̂[" f ", " U "]" =>
  ∑ T ∈ Finset.powerset U, ((-1 : ℤ) ^ Finset.card (U \ T)) • f T

/-- The cut weight on the sites `ℤ^ι`, with the bonds based in the cube of side `2 m + 1`. -/
local notation "w∞[" a ", " m ", " S "]" => ∏ i, ∏ x ∈ B m,
  ite (x ∈ S ↔ x + Pi.single i 1 ∈ S) (1 : ℝ) (a i)

/-- The cluster coefficient `c m` for the bond weights `a`. -/
local notation "C[" a ", " m "]" => ∑ U ∈ Finset.powerset (B (m - 1)) with 0 ∈ U,
  (μ̂[fun W ↦ H[(fun S ↦ w∞[a, m, S]), m, W], U] : ℝ) / Finset.card U

/-- The `n`-th coefficient of the high-field series for the couplings `K`. -/
local notation "M[" K ", " n "]" => ((Nat.choose (2 * n) n : ℝ) -
  2 * ∑ m ∈ Finset.Icc 1 n, (Nat.choose (2 * n) (n + m) : ℝ) * C[(fun i ↦ Real.exp (-2 * K i)),
  m]) / 4 ^ n

/-- The series `∑_{k ≥ 1} aₖ wᵏ / (2 k)`. -/
local notation "S[" a ", " w "]" => ∑' k : ℕ, a (k + 1) * w ^ (k + 1) / (2 * (k + 1))

/-- The partition function in the field `h` of the graph with bonds `E` and couplings `J`. -/
local notation "Z[" E ", " J ", " h "]" => ∑ s : _ → ℤˣ, Real.exp
  (∑ e ∈ E, J e * Sym2.mul (Sym2.map (fun x ↦ ((s x : ℤ) : ℝ)) e) + h * ∑ x, ((s x : ℤ) : ℝ))

/-- The binomial expansion of `cos²ⁿ (θ / 2)` in the cosines of the multiples of `θ`. -/
private lemma pow_one_add_re_div_two {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) :
    ((1 + z.re) / 2) ^ n = (((2 * n).choose n : ℝ) +
      2 * ∑ m ∈ Icc 1 n, ((2 * n).choose (n + m) : ℝ) * (z ^ m).re) / 4 ^ n := by
  have h1 : z * conj z = 1 := by rw [Complex.mul_conj', hz]; simp
  have h2 : ((4 : ℂ) * ((1 + z.re) / 2 : ℝ)) ^ n = (1 + z) ^ (2 * n) * conj z ^ n := by
    rw [pow_mul, ← mul_pow]
    congr 1
    have h3 : (z.re : ℂ) = (z + conj z) / 2 := Complex.re_eq_add_conj z
    push_cast
    rw [h3]
    linear_combination (-z - 2) * h1
  have hlow (k : ℕ) (hk : k ≤ n) : z ^ k * conj z ^ n = conj z ^ (n - k) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_sub_cancel_left, pow_add, ← mul_assoc, ← mul_pow, h1, one_pow, one_mul]
  have hhigh (m : ℕ) : z ^ (n + m) * conj z ^ n = z ^ m := by
    rw [pow_add, mul_right_comm, ← mul_pow, h1, one_pow, one_mul]
  have h4 : (1 + z) ^ (2 * n) * conj z ^ n = ((2 * n).choose n : ℂ) +
      ∑ m ∈ range n, ((2 * n).choose (n + (m + 1)) : ℂ) * (z ^ (m + 1) + conj z ^ (m + 1)) := by
    rw [add_comm (1 : ℂ) z, add_pow, sum_mul, show 2 * n + 1 = (n + 1) + n by lia,
      sum_range_add]
    have hfirst : ∑ k ∈ range (n + 1), z ^ k * 1 ^ (2 * n - k) * ((2 * n).choose k : ℂ) *
        conj z ^ n = ∑ j ∈ range (n + 1), ((2 * n).choose (n + j) : ℂ) * conj z ^ j := by
      rw [← sum_range_reflect (fun j ↦ ((2 * n).choose (n + j) : ℂ) * conj z ^ j)]
      refine sum_congr rfl fun k hk ↦ ?_
      have hk' : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
      rw [one_pow, mul_one, mul_right_comm, hlow k hk', Nat.add_sub_cancel, mul_comm,
        show n + (n - k) = 2 * n - k by lia, Nat.choose_symm (by lia)]
    have hsecond (m : ℕ) : z ^ (n + 1 + m) * 1 ^ (2 * n - (n + 1 + m)) *
        ((2 * n).choose (n + 1 + m) : ℂ) * conj z ^ n =
        ((2 * n).choose (n + (m + 1)) : ℂ) * z ^ (m + 1) := by
      rw [show n + 1 + m = n + (m + 1) by lia, one_pow, mul_one, mul_right_comm, hhigh, mul_comm]
    simp only [hfirst, hsecond]
    rw [sum_range_succ', Nat.add_zero, pow_zero, mul_one, add_right_comm, ← sum_add_distrib,
      add_comm]
    congr 1
    exact sum_congr rfl fun m _ ↦ by ring
  have h5 : ∑ m ∈ Icc 1 n, ((2 * n).choose (n + m) : ℝ) * (z ^ m).re =
      ∑ m ∈ range n, ((2 * n).choose (n + (m + 1)) : ℝ) * (z ^ (m + 1)).re := by
    rw [range_eq_Ico, sum_Ico_add' (fun m ↦ ((2 * n).choose (n + m) : ℝ) * (z ^ m).re), zero_add,
      Ico_add_one_right_eq_Icc]
  have h6 := congrArg Complex.re (h2.trans h4)
  rw [mul_pow, show ((4 : ℂ) ^ n) = ((4 ^ n : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re, Complex.add_re, Complex.natCast_re,
    Complex.re_sum] at h6
  rw [eq_div_iff (by positivity), mul_comm, h6, h5, mul_sum]
  congr 1
  refine sum_congr rfl fun m _ ↦ ?_
  rw [← map_pow, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
    Complex.add_re, Complex.conj_re]
  ring

/-- The logarithmic derivative of `∏ x, (1 - r x X)` collects the power sums of the `r x`. -/
private lemma X_mul_derivative_prod_one_sub {κ : Type*} (s : Finset κ) (r : κ → ℂ) :
    X * d⁄dX (∏ x ∈ s, (1 - C (r x) * X)) = (∏ x ∈ s, (1 - C (r x) * X)) *
      -∑ x ∈ s, C (r x) * X * mk (fun k ↦ r x ^ k) := by
  classical
  have hgeom (c : ℂ) : (1 - C c * X) * mk (fun k ↦ c ^ k) = 1 := by
    have h := congrArg (rescale c) (mk_one_mul_one_sub_eq_one ℂ)
    rw [map_mul, rescale_mk, map_sub, map_one, rescale_X] at h
    simpa [mul_comm] using h
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hd : d⁄dX (1 - C (r x) * X) = -C (r x) := by
      rw [map_sub, Derivation.map_one_eq_zero, Derivation.leibniz, derivative_X, derivative_C]
      simp
    rw [prod_insert hx, sum_insert hx, Derivation.leibniz, hd, smul_eq_mul, smul_eq_mul]
    linear_combination (1 - C (r x) * X) * ih +
      (C (r x) * X * ∏ y ∈ s, (1 - C (r y) * X)) * hgeom (r x)

section Group

variable {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V] (g : ι → V)

/-- The cut weight on the Cayley graph of `V`. -/
local notation "wV[" a ", " S "]" =>
  ∏ i, ∏ x : V, ite (x ∈ S ↔ x + g i ∈ S) (1 : ℝ) (a i)

omit [DecidableEq ι] in
/-- The partition polynomial of a Cayley graph factorizes through its Lee–Yang zeros. -/
private lemma map_partition_eq_prod (a : ι → ℝ) {r : V → ℂ}
    (hr : ∀ t : ℂ, ∑ S : Finset V, t ^ #S * ((wV[a, S] : ℝ) : ℂ) = ∏ x, (t - r x)) :
    PowerSeries.map Complex.ofRealHom (E[(fun S ↦ wV[a, S]), univ] : ℝ⟦X⟧) =
      ∏ x, (1 - C (r x) * X) := by
  have hsymm (S : Finset V) : wV[a, Sᶜ] = wV[a, S] := by
    simp only [mem_compl, not_iff_not]
  set P : Polynomial ℂ := ∑ S : Finset V, Polynomial.monomial #S ((wV[a, S] : ℝ) : ℂ) with hP
  set Q : Polynomial ℂ := ∏ x, (1 - Polynomial.C (r x) * Polynomial.X) with hQ
  have hPQ : P = Q := by
    refine Polynomial.eq_of_infinite_eval_eq P Q ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono
      fun t ht ↦ ?_)
    replace ht : t ≠ 0 := ht
    have h1 : P.eval t = t ^ Fintype.card V * ∑ S : Finset V, t⁻¹ ^ #S * ((wV[a, S] : ℝ) : ℂ) := by
      rw [hP, Polynomial.eval_finsetSum, mul_sum]
      refine (Equiv.sum_comp (Equiv.ofBijective compl compl_involutive.bijective) _).symm.trans
        (sum_congr rfl fun S _ ↦ ?_)
      rw [Equiv.ofBijective_apply, Polynomial.eval_monomial, hsymm, ← card_compl_add_card S,
        pow_add, inv_pow]
      field_simp
    have h2 : Q.eval t = t ^ Fintype.card V * ∏ x, (t⁻¹ - r x) := by
      rw [hQ, Polynomial.eval_prod, ← card_univ, ← prod_const, ← prod_mul_distrib]
      refine prod_congr rfl fun x _ ↦ ?_
      rw [mul_sub, mul_inv_cancel₀ ht, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_comm]
    change P.eval t = Q.eval t
    rw [h1, h2, hr]
  have h := congrArg (fun p : Polynomial ℂ ↦ (p : ℂ⟦X⟧)) hPQ
  simp only [hP, hQ, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum, map_prod, map_sub,
    map_one, map_mul] at h
  simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_monomial,
    Polynomial.coe_C, Polynomial.coe_X] at h
  rw [← h, powerset_univ, map_sum]
  refine sum_congr rfl fun S _ ↦ PowerSeries.ext fun k ↦ ?_
  simp only [coeff_map, coeff_monomial, apply_ite Complex.ofRealHom, map_zero,
    Complex.ofRealHom_eq_coe]

omit [DecidableEq ι] in
/-- **The Lee–Yang zeros of a Cayley graph have power sums given by the cluster coefficients.** -/
lemma sum_pow_eq_neg_coeff (a : ι → ℝ) {r : V → ℂ}
    (hr : ∀ t : ℂ, ∑ S : Finset V, t ^ #S * ((wV[a, S] : ℝ) : ℂ) = ∏ x, (t - r x)) {m : ℕ}
    (hm : 0 < m) : ∑ x, r x ^ m = -((H[(fun S ↦ wV[a, S]), m, univ] : ℝ) : ℂ) := by
  set F : ℝ⟦X⟧ := E[(fun S ↦ wV[a, S]), univ] with hF
  have hF0 : constantCoeff F ≠ 0 := by
    have : constantCoeff F = 1 := by
      rw [hF, map_sum, sum_eq_single ∅]
      · simp [← coeff_zero_eq_constantCoeff_apply]
      · intro S _ hS
        rw [← coeff_zero_eq_constantCoeff_apply, coeff_monomial, ite_eq_right]
        simpa [eq_comm] using hS
      · simp
    rw [this]
    exact one_ne_zero
  have hmap : PowerSeries.map Complex.ofRealHom F = ∏ x, (1 - C (r x) * X) :=
    map_partition_eq_prod g a hr
  have hdmap (G : ℝ⟦X⟧) : PowerSeries.map Complex.ofRealHom (d⁄dX G) =
      d⁄dX (PowerSeries.map Complex.ofRealHom G) := by
    ext k
    simp [coeff_derivative]
  have hlog : PowerSeries.map Complex.ofRealHom (X * d⁄dX F * F⁻¹) =
      -∑ x, C (r x) * X * mk (fun k ↦ r x ^ k) := by
    have h0 : PowerSeries.map Complex.ofRealHom F ≠ 0 := fun h ↦ hF0 (by
      have := congrArg (constantCoeff) h
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, map_zero] at this
      simpa using this)
    refine mul_left_cancel₀ h0 ?_
    rw [← map_mul, mul_left_comm, PowerSeries.mul_inv_cancel _ hF0, mul_one, map_mul,
      PowerSeries.map_X, hdmap, hmap, X_mul_derivative_prod_one_sub]
  have h := congrArg (coeff m) hlog
  rw [coeff_map] at h
  generalize coeff m (X * d⁄dX F * F⁻¹) = c at h ⊢
  rw [map_neg, map_sum, Complex.ofRealHom_eq_coe] at h
  rw [h, neg_neg]
  refine sum_congr rfl fun x _ ↦ ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [mul_assoc, coeff_C_mul, coeff_succ_X_mul, coeff_mk, pow_succ']

/-- **Moments of the Lee–Yang zeros of a large Cayley graph.** If no nonzero `n` with
`|n i| ≤ 2 n` satisfies `∑ n i • g i = 0`, the `n`-th moment of `cos² (θ / 2)` over the zeros
`exp (i θ)` is the explicit coefficient. -/
theorem sum_pow_zeros_cayley (K : ι → ℝ) {r : V → ℂ} (hr1 : ∀ x, ‖r x‖ = 1)
    (hr : ∀ t : ℂ, ∑ S : Finset V, t ^ #S * ((wV[fun i ↦ Real.exp (-2 * K i), S] : ℝ) : ℂ) =
      ∏ x, (t - r x)) {n : ℕ}
    (hg : ∀ k : ι → ℤ, (∀ i, |k i| ≤ 2 * n) → ∑ i, k i • g i = 0 → k = 0) :
    ∑ x, ((1 + (r x).re) / 2) ^ n = Fintype.card V * M[K, n] := by
  have hsum (m : ℕ) (hm : m ∈ Icc 1 n) : ∑ x, (r x ^ m).re =
      -(Fintype.card V * C[(fun i ↦ Real.exp (-2 * K i)), m]) := by
    obtain ⟨hm1, hmn⟩ := mem_Icc.1 hm
    rw [← Complex.re_sum, sum_pow_eq_neg_coeff g _ hr hm1, Complex.neg_re, Complex.ofReal_re,
      coeff_logDeriv_cayley_eq g _ hm1 fun k hk ↦ hg k fun i ↦ (hk i).trans (by lia)]
  simp only [fun x ↦ pow_one_add_re_div_two (hr1 x) n]
  rw [← sum_div, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, sum_comm,
    mul_div_assoc', mul_sub]
  congr 1
  rw [sub_eq_add_neg, mul_left_comm, mul_sum _ _ (Fintype.card V : ℝ), ← mul_neg,
    ← sum_neg_distrib]
  congr 2
  refine sum_congr rfl fun m hm ↦ ?_
  rw [← mul_sum, hsum m hm]
  ring

end Group

section Moments

variable {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V] (g : ι → V) (K : ι → ℝ)

/-- The bond `(x, x + g i)` as an unordered pair. -/
local notation "bond" => fun p : V × ι ↦ s(Prod.fst p, Prod.fst p + g (Prod.snd p))

/-- The bonds of the Cayley graph. -/
local notation "𝔈" => Finset.image bond Finset.univ

/-- The couplings of the Cayley graph. -/
local notation "𝔍" => Function.extend bond (fun p ↦ K (Prod.snd p)) 0

omit [DecidableEq ι] [Fintype V] [DecidableEq V] in
/-- Without short relations distinct pairs `(x, i)` give distinct bonds. -/
lemma injective_bond
    (hg : ∀ k : ι → ℤ, (∀ i, |k i| ≤ 2) → ∑ i, k i • g i = 0 → k = 0) :
    Function.Injective bond := by
  classical
  have hsingle (i : ι) (e : ℤ) : ∑ j, (Pi.single i e : ι → ℤ) j • g j = e • g i := by
    rw [sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp), Pi.single_eq_same]
  have habs (i j : ι) : |(Pi.single i 1 : ι → ℤ) j| ≤ 1 := by
    rcases eq_or_ne j i with rfl | h <;> simp [*]
  rintro ⟨x, i⟩ ⟨y, j⟩ h
  rcases Sym2.eq_iff.1 h with ⟨rfl, h2⟩ | ⟨h1, h2⟩
  · have hij : (Pi.single i 1 - Pi.single j 1 : ι → ℤ) = 0 := by
      refine hg _ (fun k ↦ (abs_sub _ _).trans (by
        have := habs i k
        have := habs j k
        lia)) ?_
      simp only [Pi.sub_apply, sub_smul, sum_sub_distrib, hsingle, one_smul]
      exact sub_eq_zero.2 (add_left_cancel h2)
    have := congrFun (sub_eq_zero.1 hij) i
    rcases eq_or_ne i j with rfl | hne
    · rfl
    · simp [hne] at this
  · have hij : (Pi.single i 1 + Pi.single j 1 : ι → ℤ) = 0 := by
      refine hg _ (fun k ↦ (abs_add_le _ _).trans (by
        have := habs i k
        have := habs j k
        lia)) ?_
      simp only [Pi.add_apply, add_smul, sum_add_distrib, hsingle, one_smul]
      simp only at h1 h2
      rw [h1, add_assoc, add_eq_left] at h2
      rwa [add_comm]
    have h3 := congrFun hij i
    have h4 : (0 : ℤ) ≤ (Pi.single j 1 : ι → ℤ) i := by
      rcases eq_or_ne i j with rfl | h <;> simp [*]
    rw [Pi.add_apply, Pi.single_eq_same, Pi.zero_apply] at h3
    lia

omit [DecidableEq ι] in
/-- The sum over the bonds of the Cayley graph, direction by direction. -/
private lemma sum_bond (hinj : Function.Injective bond) (F : Sym2 V → ℝ) :
    ∑ e ∈ 𝔈, 𝔍 e * F e = ∑ i, K i * ∑ x, F s(x, x + g i) := by
  rw [sum_image hinj.injOn]
  simp only [hinj.extend_apply]
  rw [Fintype.sum_prod_type_right]
  exact sum_congr rfl fun i _ ↦ by rw [mul_sum]

omit [DecidableEq ι] in
/-- The cut weight of the bonds of the Cayley graph. -/
lemma prod_bond (hinj : Function.Injective bond) (S : Finset V) :
    ∏ e ∈ 𝔈, (if ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S) then 1
      else (Real.exp (-2 * 𝔍 e) : ℂ)) =
    ((∏ i, ∏ x, ite (x ∈ S ↔ x + g i ∈ S) (1 : ℝ) (Real.exp (-2 * K i)) : ℝ) : ℂ) := by
  rw [prod_image hinj.injOn]
  simp only [hinj.extend_apply, Complex.ofReal_prod]
  rw [Fintype.prod_prod_type_right]
  refine prod_congr rfl fun i _ ↦ prod_congr rfl fun x _ ↦ ?_
  have h : (∀ u ∈ s(x, x + g i), ∀ v ∈ s(x, x + g i), (u ∈ S ↔ v ∈ S)) ↔
      (x ∈ S ↔ x + g i ∈ S) := by
    simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq]
    tauto
  simp only [h, apply_ite Complex.ofReal, Complex.ofReal_one]

omit [DecidableEq ι] in
/-- The couplings of the Cayley graph add up to `|V| ∑ i, K i`. -/
private lemma sum_bond_one (hinj : Function.Injective bond) :
    ∑ e ∈ 𝔈, 𝔍 e = Fintype.card V * ∑ i, K i := by
  have h := sum_bond g K hinj fun _ ↦ 1
  simp only [mul_one, sum_const, card_univ, nsmul_eq_mul] at h
  rw [h, mul_sum]
  exact sum_congr rfl fun i _ ↦ mul_comm _ _

omit [DecidableEq ι] in
/-- The pressure of a Cayley graph through the moments of its Lee–Yang zeros `r x`. -/
lemma cayley_pressure_eq (hinj : Function.Injective bond) {r : V → ℂ}
    (hr1 : ∀ x, ‖r x‖ = 1) (hr : ∀ t : ℂ, ∑ S : Finset V, t ^ #S *
      ∏ e ∈ 𝔈, (if ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S) then 1
        else (Real.exp (-2 * 𝔍 e) : ℂ)) = ∏ x, (t - r x)) (h : ℝ) :
    log Z[𝔈, 𝔍, h] / Fintype.card V = ∑ i, K i + log (2 * cosh h) -
      S[fun k : ℕ ↦ (∑ x : V, ((1 + (r x).re) / 2 : ℝ) ^ k) / (Fintype.card V : ℝ),
        1 / cosh h ^ 2] := by
  have hV0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hlam0 (x : V) : 0 ≤ (1 + (r x).re) / 2 := by
    have := (abs_le.1 ((Complex.abs_re_le_norm (r x)).trans_eq (hr1 x))).1
    linarith
  obtain ⟨hpos, hlog⟩ := log_sum_exp_field_eq 𝔈 𝔍 hr1 hr h
  have hser := hasSum_moments_series (w := 1 / cosh h ^ 2) hlam0 (by positivity)
    fun x ↦ by
      rw [mul_one_div]
      linarith [hpos x]
  rw [hser.tsum_eq, hlog, sum_bond_one g K hinj, sum_add_distrib, sum_const, card_univ,
    nsmul_eq_mul, ← sum_div, sum_neg_distrib]
  simp only [mul_one_div]
  field_simp
  ring

/-- **The pressure of a large Cayley graph** is a series in `w = 1 / cosh² h` whose coefficients
are moments of the Lee–Yang zeros, and the first of them are the explicit coefficients. -/
private lemma exists_cayley_moments (hK : ∀ i, 0 ≤ K i)
    (hg : ∀ k : ι → ℤ, (∀ i, |k i| ≤ 2) → ∑ i, k i • g i = 0 → k = 0) :
    ∃ m : ℕ → ℝ, (∀ k, m k ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ N, 0 < N → ∀ M, ∑ k ∈ range M, m (N + 1 + k) / (N + 1 + k : ℕ) ≤ √(π / N)) ∧
      (∀ n : ℕ, (∀ k : ι → ℤ, (∀ i, |k i| ≤ 2 * n) → ∑ i, k i • g i = 0 → k = 0) →
        m n = M[K, n]) ∧
      ∀ h, log Z[𝔈, 𝔍, h] / Fintype.card V =
        ∑ i, K i + log (2 * cosh h) - S[m, 1 / cosh h ^ 2] := by
  have hinj := injective_bond g hg
  have hV0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hJ0 : ∀ e ∈ 𝔈, 0 ≤ 𝔍 e := fun e he ↦ by
    obtain ⟨p, -, rfl⟩ := mem_image.1 he
    rw [hinj.extend_apply]
    exact hK _
  obtain ⟨m, hm, hanti, hbox, hinv⟩ := exists_moments_of_ferromagnet 𝔈 𝔍 hJ0
  obtain ⟨hm0, hid⟩ := hbox Fintype.card_pos
  obtain ⟨r, hr1, hr⟩ := exists_sum_pow_card_mul_prod_cut_eq_prod 𝔈
    (fun e ↦ Real.exp (-2 * 𝔍 e)) fun e he ↦ (Real.abs_exp _).le.trans
      (Real.exp_le_one_iff.2 (by linarith [hJ0 e he]))
  set lam : V → ℝ := fun x ↦ (1 + (r x).re) / 2 with hlam
  have hre (x : V) : (r x).re ∈ Set.Icc (-1 : ℝ) 1 :=
    abs_le.1 ((Complex.abs_re_le_norm _).trans_eq (hr1 x))
  have hlam0 (x : V) : lam x ∈ Set.Icc (0 : ℝ) 1 := by
    simp only [hlam]
    exact ⟨by linarith [(hre x).1], by linarith [(hre x).2]⟩
  set m' : ℕ → ℝ := fun k ↦ (∑ x, lam x ^ k) / Fintype.card V with hm'
  have hm'1 (k : ℕ) : m' k ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (sum_nonneg fun x _ ↦ pow_nonneg (hlam0 x).1 _) (Nat.cast_nonneg _),
      div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)⟩
    refine (sum_le_sum fun x _ ↦ pow_le_one₀ (hlam0 x).1 (hlam0 x).2).trans_eq ?_
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
  have hid' := cayley_pressure_eq g K hinj hr1 hr
  have hmm : m = m' := by
    have hS : ∀ w ∈ Set.Ioo (0 : ℝ) 1, S[m, w] = S[m', w] := fun w hw ↦ by
      have h2 := one_div_cosh_artanh_sq (Set.Ioo_subset_Ioc_self hw)
      have h3 := (hid (artanh (√(1 - w)))).symm.trans (hid' (artanh (√(1 - w))))
      rw [h2, sum_bond_one g K hinj, mul_div_cancel_left₀ _ hV0] at h3
      linarith
    funext k
    cases k with
    | zero => simp [hm0, hm', hV0]
    | succ k => exact eq_of_forall_tsum_moment_series_eq hm hm'1 hS k
  refine ⟨m, hm, fun N hN M ↦ sum_div_le_sqrt_pi_div (fun k ↦ (hm k).1) hanti.antitone hinv hN M,
    fun n hn ↦ ?_, hmm ▸ hid'⟩
  have h := sum_pow_zeros_cayley g K hr1 (fun t ↦ (sum_congr rfl fun S _ ↦ by
    rw [prod_bond g K hinj]).symm.trans (hr t)) hn
  rw [hmm]
  simp only [hm', hlam, h]
  exact mul_div_cancel_left₀ _ hV0

end Moments

section Lattice

variable (K : ι → ℝ)

/-- The sites of the box of side `k + 3`. -/
local notation "Λ " k:max => Fintype.piFinset fun _ : ι ↦ Ico (0 : ℤ) ((k + 3 : ℕ) : ℤ)

/-- The sites of the periodic lattice of side `k + 3`. -/
local notation "𝕋 " k:max => (ι → ZMod (k + 3))

/-- The unit vectors of the periodic lattice. -/
local notation "e[" k "]" => fun i : ι ↦ (Pi.single i 1 : ι → ZMod (k + 3))

/-- The bonds of the periodic lattice. -/
local notation "𝔈 " k:max =>
  Finset.image (fun p : 𝕋 k × ι ↦ s(Prod.fst p, Prod.fst p + e[k] (Prod.snd p))) Finset.univ

/-- The couplings of the periodic lattice. -/
local notation "𝔍 " k:max => Function.extend
  (fun p : 𝕋 k × ι ↦ s(Prod.fst p, Prod.fst p + e[k] (Prod.snd p))) (fun p ↦ K (Prod.snd p)) 0

/-- The non-diagonal pairs of sites of the box. -/
local notation "E□ " k:max => Finset.filter (fun e : Sym2 (Λ k) ↦ ¬Sym2.IsDiag e) Finset.univ

/-- The nearest neighbour coupling restricted to the box. -/
local notation "J□ " k:max => nearestNeighbourCoupling K ∘ Sym2.map ((↑) : Λ k → ι → ℤ)

/-- A periodic lattice of side larger than `2 n` has no relation of size `2 n`. -/
lemma relation_periodic {k n : ℕ} (hk : 2 * n < k + 3) (v : ι → ℤ)
    (hv : ∀ i, |v i| ≤ 2 * n) (h : ∑ i, v i • e[k] i = 0) : v = 0 := by
  funext i
  have hi : ∑ j, (v j • e[k] j) i = 0 := by
    rw [← Finset.sum_apply]
    exact congrFun h i
  simp only [Pi.smul_apply, Pi.single_apply, smul_ite, zsmul_eq_mul, mul_one, smul_zero,
    sum_ite_eq, mem_univ, ite_true] at hi
  exact Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hi)
    ((hv i).trans_lt (by exact_mod_cast hk))

/-- Reduction modulo the side identifies the box with the periodic lattice. -/
private lemma bijective_box_periodic (k : ℕ) :
    Function.Bijective fun (x : Λ k) (i : ι) ↦ (((x : ι → ℤ) i : ℤ) : ZMod (k + 3)) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y h ↦ ?_, ?_⟩
  · refine Subtype.ext (funext fun i ↦ ?_)
    have hx := mem_Ico.1 (Fintype.mem_piFinset.1 x.property i)
    have hy := mem_Ico.1 (Fintype.mem_piFinset.1 y.property i)
    have hi := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun h i)
    have h0 := Int.eq_zero_of_abs_lt_dvd hi (abs_lt.2 (by omega))
    omega
  · rw [Fintype.card_coe, Fintype.card_piFinset, Fintype.card_fun]
    simp [ZMod.card]
    norm_cast

/-- The energies of the box and of the periodic lattice differ only by the bonds which wrap
around. -/
private lemma abs_energy_sub_le (hK : ∀ i, 0 ≤ K i) (k : ℕ) (φ : Λ k ≃ 𝕋 k)
    (hφ : ∀ x i, φ x i = (((x : ι → ℤ) i : ℤ) : ZMod (k + 3))) (σ : Λ k → ℝ)
    (hσ : ∀ x, |σ x| = 1) :
    |(∑ i, K i * ∑ x : Λ k, σ x * σ (φ.symm (φ x + e[k] i))) -
      ∑ i, K i * ∑ x : Λ k, ∑ y : Λ k,
        (if (y : ι → ℤ) = (x : ι → ℤ) + Pi.single i 1 then σ x * σ y else 0)| ≤
      (∑ i, K i) * (Fintype.card (Λ k) / (k + 3 : ℕ)) := by
  rw [← sum_sub_distrib, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (hK i), ← sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (hK i)
  have hterm (x : Λ k) : |σ x * σ (φ.symm (φ x + e[k] i)) - ∑ y : Λ k,
      (if (y : ι → ℤ) = (x : ι → ℤ) + Pi.single i 1 then σ x * σ y else 0)| ≤
      if (x : ι → ℤ) i = k + 2 then 1 else 0 := by
    have hx (j : ι) := mem_Ico.1 (Fintype.mem_piFinset.1 x.property j)
    split_ifs with h
    · rw [sum_eq_zero fun y _ ↦ ite_eq_right fun hy ↦ ?_, sub_zero, abs_mul, hσ, hσ, one_mul]
      have := mem_Ico.1 (Fintype.mem_piFinset.1 y.property i)
      rw [hy, Pi.add_apply, Pi.single_eq_same, h] at this
      omega
    · have hmem : (x : ι → ℤ) + Pi.single i 1 ∈ Λ k := by
        refine Fintype.mem_piFinset.2 fun j ↦ mem_Ico.2 ?_
        have := hx j
        rcases eq_or_ne j i with rfl | hj
        · rw [Pi.add_apply, Pi.single_eq_same]
          omega
        · rw [Pi.add_apply, Pi.single_eq_of_ne hj, add_zero]
          exact this
      have hφ' : φ.symm (φ x + e[k] i) = ⟨_, hmem⟩ := by
        refine φ.symm_apply_eq.2 (funext fun j ↦ ?_)
        rcases eq_or_ne j i with rfl | hj <;> simp [*]
      rw [sum_eq_single (⟨_, hmem⟩ : Λ k) (fun y _ hy ↦ ite_eq_right fun h' ↦
        hy (Subtype.ext h')) (by simp), ite_eq_left rfl, hφ', sub_self, abs_zero]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ ↦ hterm x).trans_eq ?_)
  have hmem : ((k : ℤ) + 2) ∈ Ico (0 : ℤ) ((k + 3 : ℕ) : ℤ) := mem_Ico.2 (by omega)
  rw [sum_coe_sort (Λ k) fun x ↦ if x i = (k : ℤ) + 2 then (1 : ℝ) else 0, sum_boole,
    Fintype.card_filter_piFinset_eq_of_mem (fun _ : ι ↦ Ico (0 : ℤ) ((k + 3 : ℕ) : ℤ)) i hmem,
    Fintype.card_coe, Fintype.card_piFinset, eq_div_iff (by positivity),
    ← mul_prod_erase univ _ (mem_univ i), prod_const, card_erase_of_mem (mem_univ i),
    card_univ, Int.card_Ico, sub_zero, Int.toNat_natCast, Nat.cast_mul, mul_comm]

/-- The pressures of the box and of the periodic lattice differ by at most `∑ i, K i / (k + 3)`. -/
lemma abs_pressure_sub_le (hK : ∀ i, 0 ≤ K i) (k : ℕ) (h : ℝ) :
    |log Z[𝔈 k, 𝔍 k, h] / Fintype.card (𝕋 k) - log Z[E□ k, J□ k, h] / Fintype.card (Λ k)| ≤
      (∑ i, K i) / (k + 3 : ℕ) := by
  set φ : Λ k ≃ 𝕋 k := Equiv.ofBijective _ (bijective_box_periodic k) with hφ
  have hcard : Fintype.card (𝕋 k) = Fintype.card (Λ k) := (Fintype.card_congr φ).symm
  have hpos : (0 : ℝ) < Fintype.card (Λ k) := Nat.cast_pos.2 (hcard ▸ Fintype.card_pos)
  have hinj := injective_bond e[k] (relation_periodic (k := k) (n := 1) (by omega))
  have hbox (σ : Λ k → ℤˣ) :
      ∑ e ∈ E□ k, (J□ k) e * Sym2.mul (Sym2.map (fun x ↦ ((σ x : ℤ) : ℝ)) e) =
      ∑ i, K i * ∑ x : Λ k, ∑ y : Λ k,
        (if (y : ι → ℤ) = (x : ι → ℤ) + Pi.single i 1
          then ((σ x : ℤ) : ℝ) * ((σ y : ℤ) : ℝ) else 0) := by
    have := hamiltonian_nearestNeighbourCoupling K (Λ k) fun x ↦ ((σ x : ℤ) : ℝ)
    rwa [hamiltonian_def, neg_inj] at this
  have hper : Z[𝔈 k, 𝔍 k, h] = ∑ σ : Λ k → ℤˣ, Real.exp
      ((∑ i, K i * ∑ x : Λ k, ((σ x : ℤ) : ℝ) * ((σ (φ.symm (φ x + e[k] i)) : ℤ) : ℝ)) +
        h * ∑ x, ((σ x : ℤ) : ℝ)) := by
    rw [← (Equiv.arrowCongr φ.symm (Equiv.refl ℤˣ)).symm.sum_comp]
    refine sum_congr rfl fun σ _ ↦ ?_
    simp only [Equiv.arrowCongr_symm, Equiv.symm_symm, Equiv.refl_symm, Equiv.arrowCongr_apply,
      Equiv.coe_refl, Function.comp_apply, id_eq]
    rw [sum_bond e[k] K hinj, Equiv.sum_comp φ.symm fun x ↦ ((σ x : ℤ) : ℝ)]
    congr 2
    refine sum_congr rfl fun i _ ↦ congrArg _ ?_
    rw [← Equiv.sum_comp φ]
    exact sum_congr rfl fun x _ ↦ by simp
  rw [hcard, ← sub_div, abs_div, abs_of_pos hpos, div_le_iff₀ hpos, hper,
    div_mul_eq_mul_div, ← mul_div_assoc']
  simp only [hbox]
  exact abs_log_sum_exp_sub_le_of_forall _ _ _ fun σ ↦
    abs_energy_sub_le K hK k φ (fun x i ↦ rfl) _ fun x ↦ by
      rcases Int.units_eq_one_or (σ x) with hx | hx <;> simp [hx]

/-- **The high-field series of the nearest-neighbour ferromagnet with explicit coefficients.** On
`ℤ^ι` with couplings `K i ≥ 0`, the pressure on growing cubes is
`∑ i, K i + log (2 cosh h) - ∑_{n ≥ 1} μ n wⁿ / (2 n)` with `w = 1 / cosh² h` and
`μ n = 4⁻ⁿ (C(2n, n) - 2 ∑_{m=1}^{n} C(2n, n+m) c m)`, where `c m` is an explicit sum over the
subsets of the cube of side `2 m - 1`. The `μ n` lie in `[0, 1]`, decrease, and the terms of order
`> N` add up to at most `w ^ (N + 1) / √N`. -/
theorem explicit_highField_series_nearestNeighbour (hK : ∀ i, 0 ≤ K i) :
    (∀ n, M[K, n] ∈ Set.Icc (0 : ℝ) 1) ∧
      TauCeti.IsCompletelyMonotoneSeq (fun n ↦ M[K, n]) ∧
      (∀ h, Tendsto (fun k : ℕ ↦ log Z[E□ k, J□ k, h] / Fintype.card (Λ k)) atTop
        (𝓝 (∑ i, K i + log (2 * cosh h) - S[fun n ↦ M[K, n], 1 / cosh h ^ 2]))) ∧
      ∀ w ∈ Set.Icc (0 : ℝ) 1, ∀ N : ℕ, 0 < N →
        ∑' k : ℕ, M[K, k + N + 1] * w ^ (k + N + 1) / (2 * ((k + N : ℕ) + 1)) ≤
          w ^ (N + 1) / √N := by
  obtain ⟨μ, hμ0, hμ, hanti, hp, htail⟩ := exists_highField_series_nearestNeighbour K hK
  choose m hm hmt hexp hid using fun k : ℕ ↦ exists_cayley_moments e[k] K hK
    (relation_periodic (k := k) (n := 1) (by omega))
  have hlim : Tendsto m atTop (𝓝 fun n ↦ M[K, n]) := tendsto_pi_nhds.2 fun n ↦
    tendsto_const_nhds.congr' <| (eventually_ge_atTop (2 * n)).mono fun k hk ↦
      (hexp k n (relation_periodic (by omega))).symm
  have hside : Tendsto (fun k : ℕ ↦ fun _ : ι ↦ k + 3) atTop atTop :=
    tendsto_atTop.2 fun b ↦ (eventually_ge_atTop (univ.sup b)).mono fun k hk i ↦
      le_add_right ((le_sup (mem_univ i)).trans hk)
  have hbox (h : ℝ) : Tendsto (fun k : ℕ ↦ log Z[E□ k, J□ k, h] / Fintype.card (Λ k)) atTop
      (𝓝 (∑ i, K i + log (2 * cosh h) - S[μ, 1 / cosh h ^ 2])) := (hp h).comp hside
  have hper (h : ℝ) : Tendsto (fun k : ℕ ↦ log Z[𝔈 k, 𝔍 k, h] / Fintype.card (𝕋 k)) atTop
      (𝓝 (∑ i, K i + log (2 * cosh h) - S[fun n ↦ M[K, n], 1 / cosh h ^ 2])) := by
    simp only [hid]
    exact (tendsto_tsum_moment_series hm hmt hlim
      ⟨by positivity, (div_le_one (pow_pos (cosh_pos h) 2)).2
        (one_le_pow₀ (one_le_cosh h))⟩).const_sub _
  have hM (n : ℕ) : M[K, n] ∈ Set.Icc (0 : ℝ) 1 :=
    isClosed_Icc.mem_of_tendsto (tendsto_pi_nhds.1 hlim n) (Eventually.of_forall fun k ↦ hm k n)
  have hμM : μ = fun n ↦ M[K, n] := by
    have hS : ∀ w ∈ Set.Ioo (0 : ℝ) 1, S[μ, w] = S[fun n ↦ M[K, n], w] := fun w hw ↦ by
      have h2 := one_div_cosh_artanh_sq (Set.Ioo_subset_Ioc_self hw)
      set h := artanh (√(1 - w))
      have h0 : Tendsto (fun k : ℕ ↦ log Z[𝔈 k, 𝔍 k, h] / Fintype.card (𝕋 k) -
          log Z[E□ k, J□ k, h] / Fintype.card (Λ k)) atTop (𝓝 0) :=
        squeeze_zero_norm (fun k ↦ abs_pressure_sub_le K hK k h)
          ((tendsto_const_div_atTop_nhds_zero_nat (∑ i, K i)).comp (tendsto_add_atTop_nat 3))
      have := tendsto_nhds_unique h0 ((hper h).sub (hbox h))
      rw [h2] at this
      linarith
    funext n
    cases n with
    | zero => simp [hμ0]
    | succ n => exact eq_of_forall_tsum_moment_series_eq hμ hM hS n
  subst hμM
  exact ⟨hM, hanti, hbox, htail⟩

omit [DecidableEq ι] in
/-- The number of bonds cut in one direction is even, so the cut weight with `a = exp (-2 K)` is a
power of `exp (-4 K)`. -/
lemma prod_ite_eq_exp_pow {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]
    (g : ι → V) (K : ℝ) (S : Finset V) :
    ∏ i, ∏ x : V, ite (x ∈ S ↔ x + g i ∈ S) (1 : ℝ) (Real.exp (-2 * K)) =
      Real.exp (-4 * K) ^ ∑ i, #{x | x ∈ S ∧ x + g i ∉ S} := by
  rw [← prod_pow_eq_pow_sum]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [prod_ite, prod_const_one, one_mul, prod_const,
    show Real.exp (-4 * K) = Real.exp (-2 * K) ^ 2 by rw [← Real.exp_natCast_mul]; ring_nf,
    ← pow_mul]
  congr 1
  have h1 : #{x | x ∈ S} = #{x | x + g i ∈ S} :=
    card_bij' (fun x _ ↦ x - g i) (fun x _ ↦ x + g i) (by simp) (by simp) (by simp) (by simp)
  set L : Finset V := {x | x ∈ S} with hL
  set R : Finset V := {x | x + g i ∈ S} with hR
  have h3 : #{x | ¬(x ∈ S ↔ x + g i ∈ S)} = #(L \ R) + #(R \ L) := by
    rw [← card_union_of_disjoint disjoint_sdiff_sdiff]
    congr 1
    ext x
    simp [hL, hR]
    tauto
  have h4 : #{x | x ∈ S ∧ x + g i ∉ S} = #(L \ R) := by
    congr 1
    ext x
    simp [hL, hR]
  rw [h3, h4, ← card_sdiff_comm h1]
  ring

/-- **The explicit coefficient is a polynomial in `exp (-4 K)`** for isotropic couplings. -/
private lemma exists_polynomial_eq_coefficient (n : ℕ) :
    ∃ P : Polynomial ℝ, ∀ K : ℝ, M[fun _ : ι ↦ K, n] = P.eval (Real.exp (-4 * K)) := by
  set w : Finset (𝕋 (2 * n)) → Polynomial ℝ := fun S ↦
    Polynomial.X ^ ∑ i, #{x | x ∈ S ∧ x + e[2 * n] i ∉ S} with hwdef
  have hw : w ∅ = 1 := by simp [hwdef]
  choose P hP using fun m ↦ exists_polynomial_coeff_logDeriv w hw univ m
  refine ⟨Polynomial.C ((4 ^ n : ℝ)⁻¹) * (Polynomial.C (Nat.choose (2 * n) n : ℝ) -
    2 * ∑ m ∈ Finset.Icc 1 n, Polynomial.C ((Nat.choose (2 * n) (n + m) : ℝ) /
      Fintype.card (𝕋 (2 * n))) * P m), fun K ↦ ?_⟩
  have hV : (Fintype.card (𝕋 (2 * n)) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_finsetSum, Polynomial.eval_ofNat]
  rw [div_eq_inv_mul]
  congr 3
  refine sum_congr rfl fun m hm ↦ ?_
  obtain ⟨hm1, hmn⟩ := mem_Icc.1 hm
  have h1 := coeff_logDeriv_cayley_eq e[2 * n] (fun _ ↦ Real.exp (-2 * K)) hm1
    (relation_periodic (k := 2 * n) (n := m) (by omega))
  have h2 := hP m (Real.exp (-4 * K))
  simp only [hwdef, Polynomial.eval_pow, Polynomial.eval_X, ← prod_ite_eq_exp_pow] at h2
  rw [← h2, h1]
  generalize C[fun _ : ι ↦ Real.exp (-2 * K), m] = c
  field_simp

/-- The partition function at the field `artanh √(1 - w)` through the high-temperature
polynomial in `w = 1 / cosh² h`. -/
private lemma log_partition_high_temperature {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) : ∃ j : Finset (Sym2 V) → ℕ, (∀ A, j A ≤ #A) ∧ ∀ K : ℝ, 0 ≤ K →
      ∀ J : Sym2 V → ℝ, (∀ e ∈ E, J e = K) → ∀ w ∈ Set.Ioo (0 : ℝ) 1,
        log (Z[E, J, artanh (√(1 - w))]) = #E * log (cosh K) +
          Fintype.card V * log (2 * cosh (artanh (√(1 - w)))) +
          log ((∑ A ∈ E.powerset,
            Polynomial.C (tanh K ^ #A) * (1 - Polynomial.X) ^ j A).eval w) := by
  obtain ⟨bd, hB, hHT⟩ := exists_sum_exp_eq_high_temperature E
  refine ⟨fun A ↦ #(bd A) / 2, fun A ↦ by have := (hB A).2; lia, fun K hK J hJ w hw ↦ ?_⟩
  have ht0 : 0 ≤ tanh K := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_nonneg (sinh_nonneg_iff.2 hK) (cosh_pos K).le
  have h2 := one_div_cosh_artanh_sq (Set.Ioo_subset_Ioc_self hw)
  set h := artanh (√(1 - w))
  have htanh : tanh h ^ 2 = 1 - w := by
    rw [← h2, tanh_eq_sinh_div_cosh, div_pow, sinh_sq]
    field_simp [(cosh_pos h).ne']
  have hZ := hHT J fun _ ↦ h
  have hBj (A) : tanh h ^ #(bd A) = (tanh h ^ 2) ^ (#(bd A) / 2) := by
    rw [← pow_mul, Nat.two_mul_div_two_of_even (hB A).1]
  simp only [prod_const, hBj, ← mul_sum] at hZ
  have hsum : ∑ A ∈ E.powerset, (∏ e ∈ A, tanh (J e)) * (tanh h ^ 2) ^ (#(bd A) / 2) =
      (∑ A ∈ E.powerset,
        Polynomial.C (tanh K ^ #A) * (1 - Polynomial.X) ^ (#(bd A) / 2)).eval w := by
    rw [Polynomial.eval_finsetSum]
    refine sum_congr rfl fun A hA ↦ ?_
    rw [prod_congr rfl fun e he ↦ by rw [hJ e (mem_powerset.1 hA he)], prod_const, htanh]
    simp
  rw [prod_congr rfl fun e he ↦ by rw [hJ e he], prod_const, card_univ, hsum] at hZ
  have hcosh : cosh K ^ #E ≠ 0 := pow_ne_zero _ (cosh_pos K).ne'
  have hfield : (2 * cosh h) ^ Fintype.card V ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero two_ne_zero (cosh_pos h).ne')
  rw [hZ, log_mul (mul_ne_zero hcosh hfield)
    (Polynomial.eval_sum_C_pow_mul_one_sub_X_pow_pos E _ ht0 w hw).ne', log_mul hcosh hfield,
    log_pow, log_pow]

/-- **The high-temperature expansion bounds the order of the coefficient**: on a large periodic
lattice `(1 + t)^(n |E|)` times the `n`-th coefficient is `tⁿ` times a polynomial in
`t = tanh K`. -/
private lemma exists_polynomial_high_temperature {n : ℕ} (hn : 0 < n) :
    ∃ (q : Polynomial ℝ) (N : ℕ), ∀ K : ℝ, 0 ≤ K →
      (1 + tanh K) ^ (N * n) * (-(Fintype.card (𝕋 (2 * n)) * M[fun _ : ι ↦ K, n] / 2)) =
        tanh K ^ n * q.eval (tanh K) := by
  have hrel : ∀ m ≤ n, ∀ v : ι → ℤ, (∀ i, |v i| ≤ 2 * m) → ∑ i, v i • e[2 * n] i = 0 → v = 0 :=
    fun m hm ↦ relation_periodic (by omega)
  have hinj := injective_bond e[2 * n] (hrel 1 hn)
  set E := 𝔈 (2 * n) with hE
  obtain ⟨j, hj, hZ⟩ := log_partition_high_temperature E
  set V := Fintype.card (𝕋 (2 * n)) with hV
  set f : ℕ → Polynomial ℝ := fun i ↦ ∑ A ∈ E.powerset,
    Polynomial.C ((-1) ^ i * ((j A).choose i : ℝ)) * Polynomial.X ^ (#A - i) with hf
  obtain ⟨q, hq⟩ := Polynomial.exists_eval_eq_pow_mul_of_recursion ((1 + Polynomial.X) ^ #E) f n
  refine ⟨q, #E, fun K hK ↦ ?_⟩
  obtain ⟨m, hm, -, hexp, hid⟩ := exists_cayley_moments e[2 * n] (fun _ ↦ K) (fun _ ↦ hK)
    (hrel 1 hn)
  set t := tanh K with ht
  have ht0 : 0 ≤ t := by
    rw [ht, tanh_eq_sinh_div_cosh]
    exact div_nonneg (sinh_nonneg_iff.2 hK) (cosh_pos K).le
  set F : Polynomial ℝ := ∑ A ∈ E.powerset,
    Polynomial.C (t ^ #A) * (1 - Polynomial.X) ^ j A with hF
  have hrec := Polynomial.natCast_mul_coeff_eq_sum_of_log_eval (F := F) hm (N := V)
    (c := V * ∑ _i : ι, K - #E * log (cosh K)) (Nat.cast_nonneg _)
    (Polynomial.eval_sum_C_pow_mul_one_sub_X_pow_pos E j ht0) (fun w hw ↦ by
      set J : Sym2 (𝕋 (2 * n)) → ℝ := Function.extend
        (fun p : 𝕋 (2 * n) × ι ↦ s(p.1, p.1 + e[2 * n] p.2)) (fun _ ↦ K) 0 with hJ
      have h1 := hZ K hK J (fun e he ↦ by
        obtain ⟨p, -, rfl⟩ := mem_image.1 he
        rw [hJ, hinj.extend_apply]) w hw
      have h2 := one_div_cosh_artanh_sq (Set.Ioo_subset_Ioc_self hw)
      have h3 := hid (artanh (√(1 - w)))
      simp only [hJ, hE] at h1 hF ⊢
      rw [h1, h2, div_eq_iff (Nat.cast_ne_zero.2 Fintype.card_ne_zero), ← hV, ← hE, ← ht,
        ← hF] at h3
      linear_combination h3)
  set g : ℕ → ℝ := fun k ↦ if k = 0 then 0 else -(V * m k / 2) with hg
  have h := hq t g (by simp [hg]) fun k ↦ by
    have hk : (k : ℝ) * F.coeff k = ∑ p ∈ antidiagonal k, F.coeff p.1 * g p.2 := hrec k
    simp only [hF] at hk
    exact Polynomial.eval_one_add_X_pow_mul_of_recursion E j hj t g k hk
  simpa only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
    ← pow_mul, hg, hn.ne', ite_false, hexp n (hrel n le_rfl)] using h

/-- **The coefficient polynomials are divisible by `(1 - y)ⁿ`.** For isotropic coupling `K ≥ 0`
and `y = exp (-4 K)` the `n`-th coefficient of the high-field series is `(1 - y)ⁿ` times a
polynomial in `y`: the high-field series is an expansion in `(1 - y) w`. -/
theorem exists_polynomial_highField_coefficient (n : ℕ) :
    ∃ Q : Polynomial ℝ, ∀ K : ℝ, 0 ≤ K →
      M[fun _ : ι ↦ K, n] = (1 - Real.exp (-4 * K)) ^ n * Q.eval (Real.exp (-4 * K)) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · exact ⟨1, fun K _ ↦ by simp⟩
  obtain ⟨P, hP⟩ := exists_polynomial_eq_coefficient (ι := ι) n
  obtain ⟨q, N, hq⟩ := exists_polynomial_high_temperature (ι := ι) hn
  have hV : (Fintype.card (𝕋 (2 * n)) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hdvd := Polynomial.X_sub_one_pow_dvd_of_dvd_comp_X_sq (n := n) (P := P)
    (Polynomial.X_sub_one_pow_dvd_comp_X_sq_of_tanh_identity (q := q) (N := N) hV fun K hK ↦ by
      have h := hq K hK
      rw [hP] at h
      rwa [show Real.exp (-2 * K) ^ 2 = Real.exp (-4 * K) by
        rw [← Real.exp_natCast_mul]; ring_nf])
  obtain ⟨Q, hQ⟩ := hdvd
  refine ⟨Polynomial.C ((-1) ^ n) * Q, fun K _ ↦ ?_⟩
  rw [hP, hQ]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]
  rw [← mul_assoc, ← mul_pow]
  congr 2
  ring

/-- The cluster coefficient is an integer polynomial in `exp (-4 K)` of degree at most `d m`:
`L ^ d` times it is one for every large side `L`, and consecutive sides are coprime. -/
lemma exists_intPolynomial_cluster {m : ℕ} (hm : 1 ≤ m) :
    ∃ R : Polynomial ℤ, R.natDegree ≤ Fintype.card ι * m ∧ ∀ K : ℝ,
      C[fun _ : ι ↦ Real.exp (-2 * K), m] =
        R.eval₂ (Int.castRingHom ℝ) (Real.exp (-4 * K)) := by
  have h (k : ℕ) (hk : 2 * m < k + 3) : ∃ P : Polynomial ℤ, P.natDegree ≤ Fintype.card ι * m ∧
      ∀ K : ℝ, P.eval₂ (Int.castRingHom ℝ) (Real.exp (-4 * K)) =
        ((k + 3) ^ Fintype.card ι : ℕ) * C[fun _ : ι ↦ Real.exp (-2 * K), m] := by
    have hcard : Fintype.card (𝕋 k) = (k + 3) ^ Fintype.card ι := by
      rw [Fintype.card_fun, ZMod.card]
    obtain ⟨P, hdeg, hP⟩ := exists_intPolynomial_coeff_logDeriv
      (fun S : Finset (𝕋 k) ↦ ∑ i, #{x | x ∈ S ∧ x + e[k] i ∉ S}) (d := Fintype.card ι)
      (by simp) (fun S ↦ by
        rw [← card_univ, ← smul_eq_mul, ← sum_const]
        exact sum_le_sum fun i _ ↦ card_le_card fun x hx ↦ (mem_filter.1 hx).2.1) univ m
    refine ⟨P, hdeg, fun K ↦ ?_⟩
    have h1 := coeff_logDeriv_cayley_eq e[k] (fun _ ↦ Real.exp (-2 * K)) hm
      (relation_periodic (k := k) (n := m) hk)
    have h2 := hP ℝ (Real.exp (-4 * K))
    simp only [← prod_ite_eq_exp_pow] at h2 ⊢
    rw [← h2, ← hcard]
    exact h1
  obtain ⟨P, hPd, hP⟩ := h (2 * m) (by omega)
  obtain ⟨Q, hQd, hQ⟩ := h (2 * m + 1) (by omega)
  have hco : Nat.Coprime ((2 * m + 3) ^ Fintype.card ι) ((2 * m + 1 + 3) ^ Fintype.card ι) := by
    refine Nat.Coprime.pow _ _ ?_
    rw [show 2 * m + 1 + 3 = 2 * m + 3 + 1 by ring]
    exact Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 hco
  refine ⟨Polynomial.C u * P + Polynomial.C v * Q,
    Polynomial.natDegree_add_le_of_degree_le
      ((Polynomial.natDegree_C_mul_le _ _).trans hPd)
      ((Polynomial.natDegree_C_mul_le _ _).trans hQd), fun K ↦ ?_⟩
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, hP K, hQ K]
  simp only [eq_intCast]
  have huv' : (u : ℝ) * ((2 * m + 3) ^ Fintype.card ι : ℕ) +
      (v : ℝ) * ((2 * m + 1 + 3) ^ Fintype.card ι : ℕ) = 1 := by exact_mod_cast huv
  generalize C[fun _ : ι ↦ Real.exp (-2 * K), m] = c
  linear_combination -c * huv'

/-- **The coefficient polynomials of the source**, `C_n = (1 - y)ⁿ B_n` with `B_n` an integer
polynomial of degree at most `(d - 1) n` (so `2 n` on the cubic lattice): for isotropic coupling
`K ≥ 0` and `y = exp (-4 K)` the `n`-th coefficient is `2 (1 - y)ⁿ B_n (y) / 4ⁿ`. -/
theorem exists_intPolynomial_highField_coefficient {n : ℕ} (hn : 1 ≤ n) :
    ∃ D : Polynomial ℤ, D.natDegree ≤ (Fintype.card ι - 1) * n ∧ ∀ K : ℝ, 0 ≤ K →
      M[fun _ : ι ↦ K, n] = 2 * (1 - Real.exp (-4 * K)) ^ n *
        D.eval₂ (Int.castRingHom ℝ) (Real.exp (-4 * K)) / 4 ^ n := by
  have h (m : ℕ) := fun hm : 1 ≤ m ↦ exists_intPolynomial_cluster (ι := ι) hm
  choose! R hRd hR using h
  set P : Polynomial ℤ := Polynomial.C (Nat.choose (2 * n - 1) n : ℤ) -
    ∑ m ∈ Finset.Icc 1 n, Polynomial.C (Nat.choose (2 * n) (n + m) : ℤ) * R m with hP
  have hPd : P.natDegree ≤ Fintype.card ι * n := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_
    obtain ⟨hm1, hmn⟩ := mem_Icc.1 hm
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      ((hRd m hm1).trans (Nat.mul_le_mul_left _ hmn))
  have hchoose : Nat.choose (2 * n) n = 2 * Nat.choose (2 * n - 1) n := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Nat.add_sub_cancel, Nat.choose_succ_succ',
      Nat.choose_symm_half]
    ring
  have hM (K : ℝ) : M[fun _ : ι ↦ K, n] =
      2 * P.eval₂ (Int.castRingHom ℝ) (Real.exp (-4 * K)) / 4 ^ n := by
    have hsum : ∑ m ∈ Finset.Icc 1 n, (Nat.choose (2 * n) (n + m) : ℝ) *
          C[fun _ : ι ↦ Real.exp (-2 * K), m] =
        ∑ m ∈ Finset.Icc 1 n, (Nat.choose (2 * n) (n + m) : ℝ) *
          (R m).eval₂ (Int.castRingHom ℝ) (Real.exp (-4 * K)) :=
      sum_congr rfl fun m hm ↦ by rw [hR m (mem_Icc.1 hm).1 K]
    rw [hsum, hchoose, hP, Polynomial.eval₂_sub, Polynomial.eval₂_finsetSum]
    simp only [Polynomial.eval₂_mul, eq_intCast, Int.cast_natCast]
    push_cast
    simp only [Polynomial.eval₂_natCast]
    ring
  obtain ⟨D, hDd, hD⟩ := Polynomial.exists_eq_one_sub_X_pow_mul (P := P) (n := n)
    (φ := Int.castRingHom ℝ) Int.cast_injective
    (by
      obtain ⟨Q, hQ⟩ := exists_polynomial_highField_coefficient (ι := ι) n
      refine ⟨Polynomial.C (4 ^ n / 2 : ℝ) * Q, Polynomial.eq_of_infinite_eval_eq _ _
        ((Set.Ioc_infinite (zero_lt_one' ℝ)).mono fun y hy ↦ ?_)⟩
      set K := -(log y) / 4 with hK
      have hK0 : 0 ≤ K := by
        have := log_nonpos hy.1.le hy.2
        rw [hK]; linarith
      have hyK : Real.exp (-4 * K) = y := by
        rw [hK, show -4 * (-(log y) / 4) = log y by ring, exp_log hy.1]
      have h1 := (hM K).symm.trans (hQ K hK0)
      rw [hyK, div_eq_iff (by positivity)] at h1
      change Polynomial.eval y _ = Polynomial.eval y _
      simp only [Polynomial.eval_map, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
      linear_combination h1 / 2)
  refine ⟨D, hDd.trans (by rw [Nat.sub_one_mul]; omega), fun K _ ↦ ?_⟩
  rw [hM, hD]
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_sub,
    Polynomial.eval₂_one, Polynomial.eval₂_X]
  ring

/-- The box pressures for the couplings `K` and `K'`, of either sign, differ by at most
`∑ i, |K' i - K i|`. -/
private lemma abs_pressure_coupling_sub_le (K' : ι → ℝ) (k : ℕ) :
    |log Z[E□ k, nearestNeighbourCoupling K' ∘ Sym2.map ((↑) : Λ k → ι → ℤ), 0] /
        Fintype.card (Λ k) - log Z[E□ k, J□ k, 0] / Fintype.card (Λ k)| ≤
      ∑ i, |K' i - K i| := by
  have hpos : (0 : ℝ) < Fintype.card (Λ k) := by
    have : Nonempty (Λ k) := ⟨⟨0, Fintype.mem_piFinset.2 fun _ ↦ mem_Ico.2 ⟨le_rfl, by positivity⟩⟩⟩
    exact Nat.cast_pos.2 Fintype.card_pos
  have hbox (L : ι → ℝ) (σ : Λ k → ℤˣ) :
      ∑ e ∈ E□ k, (nearestNeighbourCoupling L ∘ Sym2.map ((↑) : Λ k → ι → ℤ)) e *
        Sym2.mul (Sym2.map (fun x ↦ ((σ x : ℤ) : ℝ)) e) =
      ∑ i, L i * ∑ x : Λ k, ∑ y : Λ k,
        (if (y : ι → ℤ) = (x : ι → ℤ) + Pi.single i 1
          then ((σ x : ℤ) : ℝ) * ((σ y : ℤ) : ℝ) else 0) := by
    have := hamiltonian_nearestNeighbourCoupling L (Λ k) fun x ↦ ((σ x : ℤ) : ℝ)
    rwa [hamiltonian_def, neg_inj] at this
  rw [← sub_div, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  refine abs_log_sum_exp_sub_le_of_forall _ _ _ fun σ ↦ ?_
  rw [hbox, hbox, ← sum_sub_distrib, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
  rw [← sub_mul, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun x _ ↦ ?_).trans_eq (by rw [sum_const, card_univ, nsmul_one])
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h1 : #{y : Λ k | (y : ι → ℤ) = (x : ι → ℤ) + Pi.single i 1} ≤ 1 :=
    card_le_one.2 fun a ha b hb ↦ Subtype.ext <|
      (mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm
  refine le_trans (sum_le_sum fun y _ ↦ ?_) ((sum_boole _ _).trans_le (by exact_mod_cast h1))
  split_ifs
  · rcases Int.units_eq_one_or (σ x) with hx | hx <;>
      rcases Int.units_eq_one_or (σ y) with hy | hy <;> simp [hx, hy]
  · simp

/-- The zero-field series for the couplings `L`, cut after `N` terms. -/
local notation "T[" L ", " N "]" => ∑ i, L i + log 2 -
  ∑ n ∈ Finset.range N, M[L, n + 1] / (2 * (n + 1))

/-- **The error of the truncated zero-field series.** Let `p` be the zero-field pressure for the
couplings `K`, of either sign. The series for couplings `K' ≥ 0`, cut after `N` terms, differs
from `p` by at least `-∑ i, |K' i - K i|` and at most `1 / √N + ∑ i, |K' i - K i|`. The interval
is not symmetric because the truncated series lies above the pressure for `K'`. -/
theorem truncated_pressure_sub_mem_Icc (K' : ι → ℝ) (hK' : ∀ i, 0 ≤ K' i) {p : ℝ}
    (hp : Tendsto (fun k : ℕ ↦ log Z[E□ k, J□ k, 0] / Fintype.card (Λ k)) atTop (𝓝 p)) {N : ℕ}
    (hN : 0 < N) :
    T[K', N] - p ∈ Set.Icc (-∑ i, |K' i - K i|) (1 / √N + ∑ i, |K' i - K i|) := by
  obtain ⟨hM, -, hq, htail⟩ := explicit_highField_series_nearestNeighbour K' hK'
  -- the coefficients are only used through these three properties
  obtain ⟨μ, hμ⟩ : ∃ μ : ℕ → ℝ, (fun n ↦ M[K', n]) = μ := ⟨_, rfl⟩
  simp only [congrFun hμ] at hM hq htail ⊢
  have hsum : Summable fun n : ℕ ↦ μ (n + 1) / (2 * (n + 1)) := by
    refine summable_moment_series_one (C := 1) hM fun w hw ↦ ?_
    have h := htail w (Set.Ioo_subset_Icc_self hw) 1 one_pos
    rw [Nat.cast_one, sqrt_one, div_one] at h
    refine le_trans (le_of_eq (tsum_congr fun n ↦ ?_)) (h.trans (pow_le_one₀ hw.1.le hw.2.le))
    push_cast
    ring_nf
  have htail1 := htail 1 (Set.right_mem_Icc.2 zero_le_one) N hN
  simp only [one_pow, mul_one] at htail1
  have htail0 : 0 ≤ ∑' n : ℕ, μ (n + N + 1) / (2 * ((n + N : ℕ) + 1)) :=
    tsum_nonneg fun n ↦ div_nonneg (hM _).1 (by positivity)
  have hsplit := hsum.sum_add_tsum_nat_add N
  have hlip := le_of_tendsto' ((hq 0).sub hp).abs (abs_pressure_coupling_sub_le K K')
  simp only [cosh_zero, mul_one, one_pow, div_one] at hlip
  rw [abs_le] at hlip
  rw [Set.mem_Icc]
  obtain ⟨h1, h2⟩ := hlip
  constructor <;> linarith

/-- **The error of the second differences of the pressure.** For `j = 0, 1, 2` let `p j` be the
zero-field pressure for the couplings `L j`, of either sign. The second difference of the series
for couplings `K' j ≥ 0`, cut after `N` terms, approximates that of `p`. The truncation costs
`2 / √N`, not `4 / √N`, because every truncation error is nonnegative. -/
theorem abs_secondDifference_truncated_pressure_sub_le (L K' : Fin 3 → ι → ℝ)
    (hK' : ∀ j i, 0 ≤ K' j i) {p : Fin 3 → ℝ}
    (hp : ∀ j, Tendsto (fun k : ℕ ↦
      log Z[E□ k, nearestNeighbourCoupling (L j) ∘ Sym2.map ((↑) : Λ k → ι → ℤ), 0] /
        Fintype.card (Λ k)) atTop (𝓝 (p j))) {N : ℕ} (hN : 0 < N) :
    |(T[K' 0, N] - 2 * T[K' 1, N] + T[K' 2, N]) - (p 0 - 2 * p 1 + p 2)| ≤
      2 / √N + (∑ i, |K' 0 i - L 0 i| + 2 * ∑ i, |K' 1 i - L 1 i| + ∑ i, |K' 2 i - L 2 i|) := by
  have h (j : Fin 3) := truncated_pressure_sub_mem_Icc (L j) (K' j) (hK' j) (hp j) hN
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩⟩ := And.intro (h 0) (And.intro (h 1) (h 2))
  have h2 : 2 / √N = 2 * (1 / √N) := by ring
  rw [abs_le]
  constructor <;> linarith

/-- The series truncated after `N` terms for couplings `(1 - d) K' N`, with `K' N → K`, tends to
the pressure for the couplings `(1 - d) K`. -/
private lemma tendsto_truncated_pressure (K' : ℕ → ι → ℝ) (hK' : ∀ N i, 0 ≤ K' N i)
    (hlim : Tendsto K' atTop (𝓝 K)) {d p : ℝ} (hd : d ≤ 1)
    (hp : Tendsto (fun k : ℕ ↦
      log Z[E□ k, nearestNeighbourCoupling ((1 - d) • K) ∘ Sym2.map ((↑) : Λ k → ι → ℤ), 0] /
        Fintype.card (Λ k)) atTop (𝓝 p)) :
    Tendsto (fun N ↦ T[(1 - d) • K' N, N]) atTop (𝓝 p) := by
  have herr : Tendsto (fun N ↦ ∑ i, |((1 - d) • K' N) i - ((1 - d) • K) i|) atTop (𝓝 0) := by
    have h := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) ↦
      (((tendsto_pi_nhds.1 hlim i).const_mul (1 - d)).sub_const ((1 - d) * K i)).abs
    simpa only [Pi.smul_apply, smul_eq_mul, sub_self, abs_zero, sum_const_zero] using h
  have hsqrt : Tendsto (fun N : ℕ ↦ 1 / √N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  -- the truncated series is only used through its error bound
  obtain ⟨S, hS⟩ : ∃ S : (ι → ℝ) → ℕ → ℝ, ∀ L N, T[L, N] = S L N := ⟨_, fun _ _ ↦ rfl⟩
  have hN := fun N (hN : 0 < N) ↦ truncated_pressure_sub_mem_Icc ((1 - d) • K) ((1 - d) • K' N)
    (fun i ↦ mul_nonneg (sub_nonneg.2 hd) (hK' N i)) hp hN
  simp only [hS] at hN ⊢
  have h0 := tendsto_of_tendsto_of_tendsto_of_le_of_le' (neg_zero (G := ℝ) ▸ herr.neg)
    (add_zero (0 : ℝ) ▸ hsqrt.add herr)
    ((eventually_gt_atTop 0).mono fun N h ↦ (hN N h).1)
    ((eventually_gt_atTop 0).mono fun N h ↦ (hN N h).2)
  exact tendsto_sub_nhds_zero_iff.1 h0

/-- **The exponent of the second derivative of the pressure from the series.** Let `p d` be the
zero-field pressure for the couplings `(1 - d) K`, and let `K' N → K` be nonnegative. Suppose that
`d^α p'' d → A ≠ 0` as `d → 0⁺`. Then `α` is the iterated limit, first in the number `N` of terms
and then in the step `d`, of `log₂ (H N d / H N (2 d))`, where `H N d` is the second difference
quotient of the truncated series for the couplings `(1 - d) K' N`.

For isotropic coupling at the critical point, `tendsto_sInf_explicit_partialSum` provides `K' N`
from the coefficients, and the hypothesis on `p''` is the conjectured power law of the specific
heat. -/
theorem exists_tendsto_logb_secondDifference_truncated_pressure (K' : ℕ → ι → ℝ)
    (hK' : ∀ N i, 0 ≤ K' N i) (hlim : Tendsto K' atTop (𝓝 K)) {p p' p'' : ℝ → ℝ} {α A : ℝ}
    (hA0 : A ≠ 0)
    (hp : ∀ᶠ d in 𝓝[>] (0 : ℝ), Tendsto (fun k : ℕ ↦
      log Z[E□ k, nearestNeighbourCoupling ((1 - d) • K) ∘ Sym2.map ((↑) : Λ k → ι → ℤ), 0] /
        Fintype.card (Λ k)) atTop (𝓝 (p d)))
    (hd1 : ∀ᶠ d in 𝓝[>] 0, HasDerivAt p (p' d) d)
    (hd2 : ∀ᶠ d in 𝓝[>] 0, HasDerivAt p' (p'' d) d)
    (hA : Tendsto (fun d ↦ d ^ α * p'' d) (𝓝[>] 0) (𝓝 A)) :
    ∃ L : ℝ → ℝ, (∀ᶠ d in 𝓝[>] 0, Tendsto (fun N ↦ logb 2
        (((T[(1 - d) • K' N, N] - 2 * T[(1 - 2 * d) • K' N, N] + T[(1 - 3 * d) • K' N, N]) /
            d ^ 2) /
          ((T[(1 - 2 * d) • K' N, N] - 2 * T[(1 - 2 * (2 * d)) • K' N, N] +
            T[(1 - 3 * (2 * d)) • K' N, N]) / (2 * d) ^ 2)))
        atTop (𝓝 (L d))) ∧ Tendsto L (𝓝[>] 0) (𝓝 α) := by
  -- the truncated series is only used through its error bound
  obtain ⟨S, hS⟩ : ∃ S : (ι → ℝ) → ℕ → ℝ, ∀ L N, T[L, N] = S L N := ⟨_, fun _ _ ↦ rfl⟩
  simp only [hS]
  refine Real.exists_tendsto_logb_secondDifference_ratio_of_tendsto
    (G := fun N d ↦ S ((1 - d) • K' N) N) hA0 ?_ hd1 hd2 hA
  filter_upwards [hp, Ioo_mem_nhdsGT zero_lt_one] with d hpd hd
  simp only [← hS]
  exact tendsto_truncated_pressure K K' hK' hlim hd.2.le hpd

/-- The pressure for the couplings `(1 - d) K` is Lipschitz in `d`, so its derivative is bounded
near `0` wherever it exists. -/
private lemma eventually_abs_deriv_pressure_le {p p' : ℝ → ℝ}
    (hp : ∀ᶠ d in 𝓝[>] (0 : ℝ), Tendsto (fun k : ℕ ↦
      log Z[E□ k, nearestNeighbourCoupling ((1 - d) • K) ∘ Sym2.map ((↑) : Λ k → ι → ℤ), 0] /
        Fintype.card (Λ k)) atTop (𝓝 (p d)))
    (hd : ∀ᶠ d in 𝓝[>] 0, HasDerivAt p (p' d) d) :
    ∀ᶠ d in 𝓝[>] 0, |p' d| ≤ ∑ i, |K i| := by
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hp
  have hC : (0 : ℝ) ≤ ∑ i, |K i| := sum_nonneg fun i _ ↦ abs_nonneg _
  have hlip : LipschitzOnWith (∑ i, |K i|).toNNReal p (Set.Ioo 0 u) := by
    refine LipschitzOnWith.of_dist_le_mul fun d hdu d' hd'u ↦ ?_
    rw [Real.coe_toNNReal _ hC, Real.dist_eq, Real.dist_eq]
    have h := le_of_tendsto' (Filter.Tendsto.abs ((hsub hdu).sub (hsub hd'u)))
      (abs_pressure_coupling_sub_le ((1 - d') • K) ((1 - d) • K))
    refine h.trans_eq ?_
    rw [sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      show (1 - d) * K i - (1 - d') * K i = -(K i * (d - d')) by ring, abs_neg, abs_mul]
  filter_upwards [hd, Ioo_mem_nhdsGT (show (0 : ℝ) < u from hu)] with d hdd hdu
  have := hdd.le_of_lipschitzOn (isOpen_Ioo.mem_nhds hdu) hlip
  rwa [Real.norm_eq_abs, Real.coe_toNNReal _ hC] at this

/-- **The three-term formula for the exponent from the series.** In the setting of
`exists_tendsto_logb_secondDifference_truncated_pressure`, one has `α < 1`, and `α` is the iterated
limit, first in `N` and then as `x → ∞`, of
`(x² b x² - (x² - 1) b (x-1) b (x+1)) / ((x+1) b (x-1) b (x+1) - x b x²)`, where `b x` is `x` times
the second difference of the truncated series with step `x⁻¹`. -/
theorem exists_tendsto_threeTerm_truncated_pressure (K' : ℕ → ι → ℝ)
    (hK' : ∀ N i, 0 ≤ K' N i) (hlim : Tendsto K' atTop (𝓝 K)) {p p' p'' : ℝ → ℝ} {α A : ℝ}
    (hA0 : A ≠ 0)
    (hp : ∀ᶠ d in 𝓝[>] (0 : ℝ), Tendsto (fun k : ℕ ↦
      log Z[E□ k, nearestNeighbourCoupling ((1 - d) • K) ∘ Sym2.map ((↑) : Λ k → ι → ℤ), 0] /
        Fintype.card (Λ k)) atTop (𝓝 (p d)))
    (hd1 : ∀ᶠ d in 𝓝[>] 0, HasDerivAt p (p' d) d)
    (hd2 : ∀ᶠ d in 𝓝[>] 0, HasDerivAt p' (p'' d) d)
    (hA : Tendsto (fun d ↦ d ^ α * p'' d) (𝓝[>] 0) (𝓝 A)) :
    α < 1 ∧ ∃ L : ℝ → ℝ, (∀ᶠ x in atTop, Tendsto (fun N ↦
        let b : ℝ → ℝ := fun y ↦ y *
          (T[(1 - y⁻¹) • K' N, N] - 2 * T[(1 - 2 * y⁻¹) • K' N, N] +
            T[(1 - 3 * y⁻¹) • K' N, N])
        (x ^ 2 * b x ^ 2 - (x ^ 2 - 1) * b (x - 1) * b (x + 1)) /
          ((x + 1) * b (x - 1) * b (x + 1) - x * b x ^ 2)) atTop (𝓝 (L x))) ∧
      Tendsto L atTop (𝓝 α) := by
  have hα : α < 1 := Real.lt_one_of_tendsto_rpow_mul_deriv hA0 hd2
    (eventually_abs_deriv_pressure_le K hp hd1) hA
  refine ⟨hα, ?_⟩
  -- the truncated series is only used through its convergence
  obtain ⟨S, hS⟩ : ∃ S : (ι → ℝ) → ℕ → ℝ, ∀ L N, T[L, N] = S L N := ⟨_, fun _ _ ↦ rfl⟩
  simp only [hS]
  refine Real.exists_tendsto_threeTerm_secondDifference_of_tendsto
    (G := fun N d ↦ S ((1 - d) • K' N) N) hα hA0 ?_ hd1 hd2 hA
  filter_upwards [hp, Ioo_mem_nhdsGT zero_lt_one] with d hpd hd
  simp only [← hS]
  exact tendsto_truncated_pressure K K' hK' hlim hd.2.le hpd

end Lattice

/-- With equal couplings the partition function of a box does not change when the coordinates are
renamed. -/
private lemma partition_nearestNeighbour_relabel {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (β h : ℝ) (m : ℕ) :
    Z[Finset.filter (fun b : Sym2 (Fintype.piFinset fun _ : ι ↦ Ico (0 : ℤ) m) ↦ ¬b.IsDiag)
        Finset.univ, nearestNeighbourCoupling (fun _ ↦ β) ∘ Sym2.map Subtype.val, h] =
      Z[Finset.filter (fun b : Sym2 (Fintype.piFinset fun _ : κ ↦ Ico (0 : ℤ) m) ↦ ¬b.IsDiag)
        Finset.univ, nearestNeighbourCoupling (fun _ ↦ β) ∘ Sym2.map Subtype.val, h] := by
  set f : (ι → ℤ) ≃ (κ → ℤ) := Equiv.arrowCongr e (Equiv.refl ℤ) with hf
  set g := f.subtypeEquiv (p := (· ∈ Fintype.piFinset fun _ : ι ↦ Ico (0 : ℤ) m))
    (q := (· ∈ Fintype.piFinset fun _ : κ ↦ Ico (0 : ℤ) m)) fun x ↦ by
      rw [Fintype.mem_piFinset, Fintype.mem_piFinset]
      refine ⟨fun hx j ↦ hx (e.symm j), fun hx i ↦ ?_⟩
      have h := hx (e i)
      change x (e.symm (e i)) ∈ _ at h
      rwa [e.symm_apply_apply] at h
  have hstep (i : ι) : f (Pi.single i 1) = Pi.single (e i) 1 := by
    funext j
    change Pi.single (M := fun _ ↦ ℤ) i 1 (e.symm j) = Pi.single (M := fun _ ↦ ℤ) (e i) 1 j
    simp only [Pi.single_apply, e.symm_apply_eq]
  have hsub (x y : ι → ℤ) : f x - f y = f (x - y) := rfl
  have hJ (x y : ι → ℤ) : nearestNeighbourCoupling (fun _ ↦ β) s(f x, f y) =
      nearestNeighbourCoupling (fun _ ↦ β) s(x, y) := by
    rw [nearestNeighbourCoupling_apply, nearestNeighbourCoupling_apply, ← e.sum_comp]
    simp only [← hstep, hsub, f.apply_eq_iff_eq]
  refine Fintype.sum_equiv (Equiv.arrowCongr g (Equiv.refl ℤˣ)) _ _ fun s ↦ congrArg Real.exp ?_
  congr 1
  · refine sum_equiv ⟨Sym2.map g, Sym2.map g.symm, fun b ↦ by simp [Sym2.map_map],
      fun b ↦ by simp [Sym2.map_map]⟩ (fun b ↦ ?_) fun b _ ↦ ?_
    · simp [Sym2.isDiag_map g.injective]
    induction b using Sym2.ind with
    | _ x y =>
      simp only [Equiv.coe_fn_mk, Sym2.map_mk, Function.comp_apply, Sym2.mul_mk,
        Equiv.arrowCongr_apply, Equiv.coe_refl, g.symm_apply_apply]
      exact congrArg (· * _) (hJ x y).symm
  · refine congrArg _ (Fintype.sum_equiv g _ _ fun x ↦ ?_)
    simp

/-- The explicit coefficients satisfy the hypotheses of
`TauCeti.tendsto_sInf_highField_partialSum`. -/
private lemma explicit_representation {d : ℕ} (e : ι ≃ Fin d) {β : ℝ} (hβ : 0 ≤ β)
    (μ : ℕ → ℝ) (hμ : μ = fun n ↦ M[(fun _ : ι ↦ β), n]) :
    μ 0 = 1 ∧ (∀ k, μ k ∈ Set.Icc (0 : ℝ) 1) ∧ Antitone μ ∧
      ∃ c, ∀ h, Tendsto (fun n : ℕ ↦ Real.log (∫ s, Real.exp (SimpleGraph.isingEnergy
          (SimpleGraph.induce (SetLike.coe (Fintype.piFinset fun _ : Fin d ↦ Ico (0 : ℤ) n))
            (TauCeti.latticeGraph d)) (fun _ ↦ h) (fun _ ↦ β) s) ∂MeasureTheory.Measure.count) /
          #(Fintype.piFinset fun _ : Fin d ↦ Ico (0 : ℤ) n)) atTop
        (𝓝 (c + Real.log (2 * Real.cosh h) - S[μ, 1 / Real.cosh h ^ 2])) := by
  obtain ⟨hI, hcm, hp, -⟩ :=
    explicit_highField_series_nearestNeighbour (fun _ : ι ↦ β) fun _ ↦ hβ
  subst hμ
  refine ⟨by simp, hI, hcm.antitone, ∑ _ : ι, β, fun h ↦ ?_⟩
  refine (tendsto_add_atTop_iff_nat 3).1 ((hp h).congr fun k ↦ ?_)
  rw [partition_nearestNeighbour_relabel e, TauCeti.sum_exp_nearestNeighbour_eq,
    Fintype.card_coe]
  simp only [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_congr e]
  rfl

/-- **The critical inverse temperature from the explicit coefficients.** On `ℤ^ι` with at least
two coordinates, let `X_N β` be the sum of the first `N + 1` coefficients `μ n` of the high-field
series with all couplings equal to `β`, and let `a N → ∞` with `a N = o(√N)`. Then the first
`β ≥ 0` with `a N ≤ X_N β` tends to the critical inverse temperature. -/
theorem tendsto_sInf_explicit_partialSum (hd : 2 ≤ Fintype.card ι) {a : ℕ → ℝ}
    (ha : Tendsto a atTop atTop) (ha' : Tendsto (fun N : ℕ ↦ a N / √(N + 1)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ sInf {β : ℝ | 0 ≤ β ∧
        a N ≤ ∑ n ∈ Finset.range (N + 1), M[(fun _ : ι ↦ β), n]}) atTop
      (𝓝 (TauCeti.isingCriticalBeta (Fintype.card ι)).toReal) := by
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ → ℕ → ℝ, ∀ β, μ β = fun n ↦ M[(fun _ : ι ↦ β), n] :=
    ⟨_, fun _ ↦ rfl⟩
  simp only [← fun β n ↦ congrFun (hμ β) n]
  exact TauCeti.tendsto_sInf_highField_partialSum hd
    (fun β hβ ↦ explicit_representation (Fintype.equivFin ι) hβ (μ β) (hμ β)) ha ha'

end Ising
