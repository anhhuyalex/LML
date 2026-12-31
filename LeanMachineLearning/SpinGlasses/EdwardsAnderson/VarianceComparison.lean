/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.CharacterEnergy
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingEnergy
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.UniformOn
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.Sym2Sum
import LeanMachineLearning.ForMathlib.Analysis.WeightedHolder
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.OrthogonalDiagonalization
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.SpectralTraceBound
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.CharacterInterpolation
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.Data.Sym.Sym2
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Spin glasses with a transitive symmetry group are close to the Sherrington–Kirkpatrick model

We compare a spin glass with independent centred Gaussian couplings of the variances `β² w e`, one
for each unordered pair `e` of spins, with the model whose variances are all equal to `β² / N`. The
matrix `w` is symmetric and stochastic, and its symmetries act transitively on the spins.

The derivative of the free energy between the two models is the trace of `w - 1 / N` against the
matrix of the mean overlaps `q (x a * x b)`. Because of the symmetry the mean overlap `q (x a)` does
not depend on `a`, so the overlaps can be replaced by the connected overlaps. If small Gaussian
fields with a hierarchy of `n` levels are added, then the average of these matrices over the levels
is bounded by a constant, up to a small error. So only the large eigenvalues of `w` contribute.

## Main results

* `SpinGlasses.abs_integral_log_sub_le_of_diagonalization`: the bound in terms of the eigenvalues
  of `w`.
* `SpinGlasses.abs_integral_log_sub_le_trace_pow`: the bound in terms of the traces of the powers of
  `w`.
* `SpinGlasses.abs_integral_log_sub_le_rpow_sum_sq`: the bound `(1 + 4 β²) s ^ (1 / 5)`, where `s`
  is the sum of the squares of a row of `w`.

## References

* [E. Marinari, J.-C. Mourrat, G. Parisi, *The Edwards-Anderson model in large dimension*,
  arXiv:2612.39737, 2026], Sections 4 and 5. There `w` is the normalized adjacency matrix of a
  graph.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix
open SimpleGraph (edgeCharacter)

namespace SpinGlasses

variable {V : Type*} [Fintype V]

variable {m : Type*} [Fintype m] [DecidableEq m] {A W S : Matrix V V ℝ} {U : Matrix V m ℝ}
  {l : m → ℝ}

/-- **The spectral estimate.** Let `A = U diag(l) Uᵀ` be a symmetric stochastic matrix on a set with
`N` elements, and let `W` be a positive semidefinite matrix with `W ≤ Λ + S` and diagonal entries of
at most `n`, where the diagonal entries of `S` are at most `s`. Then the sum of the entries of
`(A - 1 / N) W` is small if the weighted sums of the numbers `|l i|` are small. -/
private theorem abs_sum_sub_inv_card_mul_le [DecidableEq V] (hU : U * Uᵀ = 1) (hU' : Uᵀ * U = 1)
    (hA : A = U * Matrix.diagonal l * Uᵀ) (h0 : ∀ i j, 0 ≤ A i j) (h1 : ∀ i, ∑ j, A i j = 1)
    (hW : W.PosSemidef) (hS : S.PosSemidef) {Λ n B s : ℝ} (hΛ : 0 ≤ Λ) (hn : 0 < n)
    (h : (Λ • (1 : Matrix V V ℝ) + S - W).PosSemidef) (hWn : ∀ i, W i i ≤ n)
    (hSs : ∀ i, S i i ≤ s) (hB : ∀ u : m → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ n⁻¹ * Λ) →
      ∑ i, u i ≤ Fintype.card V → ∑ i, |l i| * u i ≤ B * Fintype.card V) :
    n⁻¹ * |∑ i, ∑ j, (A i j - (Fintype.card V : ℝ)⁻¹) * W i j| ≤
      Fintype.card V * (n⁻¹ * s + B) := by
  have hAs (i j : V) : A i j = A j i := by
    have h2 : Aᵀ = A := by simp [hA, Matrix.mul_assoc]
    exact congrFun (congrFun h2 j) i
  have hWs (i j : V) : W i j = W j i := by simpa using (hW.isHermitian.apply i j).symm
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  have hN : (Fintype.card V : ℝ) ≠ 0 := by positivity
  set R : Matrix V V ℝ := Matrix.of fun _ _ => (Fintype.card V : ℝ)⁻¹ with hR
  have hAR : A * R = R := by
    ext i j
    simp [hR, Matrix.mul_apply, ← Finset.sum_mul, h1]
  have hRA : R * A = R := by
    ext i j
    simp [hR, Matrix.mul_apply, ← Finset.mul_sum, fun i => hAs i j, h1]
  have hRR : R * R = R := by
    ext i j
    simp [hR, Matrix.mul_apply, hN]
  obtain ⟨u, hu, hus, htr⟩ := Matrix.exists_abs_trace_mul_mul_le_of_diagonalization (Q := 1 - R)
    hU hU' hA (Matrix.abs_le_one_of_diagonalization hU' hA h0 h1)
    (by ext i j; simp [hR, Matrix.one_apply, eq_comm])
    (by simp [Matrix.mul_sub, Matrix.sub_mul, hRR])
    (by simp [Matrix.mul_sub, Matrix.sub_mul, hAR, hRA]) hW hS hΛ h
  have h3 : ∑ i, ∑ j, (A i j - (Fintype.card V : ℝ)⁻¹) * W i j = (A * (1 - R) * W).trace := by
    rw [Matrix.mul_sub, hAR, Matrix.mul_one, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply, hR, Matrix.of_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hWs i j]
  have h4 := hB (fun i => n⁻¹ * u i) (fun i => ⟨by have := (hu i).1; positivity,
    mul_le_mul_of_nonneg_left (hu i).2 (by positivity)⟩) (by
      rw [← Finset.mul_sum, inv_mul_le_iff₀ hn]
      refine hus.trans ((Finset.sum_le_sum fun i _ => hWn i).trans_eq ?_)
      simp [mul_comm])
  have h5 : S.trace ≤ Fintype.card V * s :=
    (Finset.sum_le_sum fun i _ => hSs i).trans_eq (by simp)
  have h6 : ∑ i, |l i| * (n⁻¹ * u i) = n⁻¹ * ∑ i, |l i| * u i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h6] at h4
  rw [h3]
  have h7 := mul_le_mul_of_nonneg_left (htr.trans (add_le_add_left h5 _)) (inv_pos.2 hn).le
  linarith

/-- The derivative along the interpolation from the complete graph to the variances `w` is a sum
over the ordered pairs of `w - 1 / N` times the overlaps `M i a b`. Because the rows of `w - 1 / N`
have the sum zero, a constant `p i * p i` can be subtracted from the overlaps. -/
private theorem interpolation_term_eq {w : Sym2 V → ℝ} (h1 : ∀ i, ∑ j, w s(i, j) = 1) (β : ℝ)
    {n : ℕ} (hn : n ≠ 0) {M : Fin n → V → V → ℝ} {p : Fin n → ℝ} {Q : Fin n → Sym2 V → ℝ}
    (hQ : ∀ i a b, Q i s(a, b) = M i a b) (hQd : ∀ i a, Q i s(a, a) = 1) :
    2⁻¹ * ∑ e, (β ^ 2 * w e - β ^ 2 * (Fintype.card V : ℝ)⁻¹) * (1 - (n : ℝ)⁻¹ * ∑ i, Q i e) =
      -(β ^ 2 / 4) * ((n : ℝ)⁻¹ * ∑ a, ∑ b, (w s(a, b) - (Fintype.card V : ℝ)⁻¹) *
        ∑ i, (M i a b - p i * p i)) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hN : (Fintype.card V : ℝ) ≠ 0 := by positivity
  have hsum := Sym2.sum_sum_mk_eq_two_nsmul_sum (f := fun e => (β ^ 2 * w e -
    β ^ 2 * (Fintype.card V : ℝ)⁻¹) * (1 - (n : ℝ)⁻¹ * ∑ i, Q i e)) fun a => by simp [hQd, hn']
  rw [nsmul_eq_mul, Nat.cast_ofNat] at hsum
  rw [← inv_mul_cancel_left₀ (two_ne_zero' ℝ) (∑ e, _), ← hsum]
  simp only [hQ]
  have h2 : ∑ a, ∑ b, (w s(a, b) - (Fintype.card V : ℝ)⁻¹) = 0 := by
    simp [Finset.sum_sub_distrib, h1, hN]
  have h3 (a b : V) : (β ^ 2 * w s(a, b) - β ^ 2 * (Fintype.card V : ℝ)⁻¹) *
      (1 - (n : ℝ)⁻¹ * ∑ i, M i a b) =
      β ^ 2 * (1 - (n : ℝ)⁻¹ * ∑ i, p i * p i) * (w s(a, b) - (Fintype.card V : ℝ)⁻¹) -
        β ^ 2 * (n : ℝ)⁻¹ * ((w s(a, b) - (Fintype.card V : ℝ)⁻¹) *
          ∑ i, (M i a b - p i * p i)) := by
    rw [Finset.sum_sub_distrib]
    ring
  have h4 (C D : ℝ) (x y : V → V → ℝ) : ∑ a, ∑ b, (C * x a b - D * y a b) =
      C * ∑ a, ∑ b, x a b - D * ∑ a, ∑ b, y a b := by
    simp only [Finset.sum_sub_distrib, Finset.mul_sum]
  simp only [h3]
  rw [h4, h2]
  ring

/-- The last step of the comparison: the bounds for the derivative and for the error term are put
together. -/
private theorem abs_le_of_abs_sub_le {F Y N β η B b : ℝ} {K q n : ℕ} (hK : 0 < K) (hq : 0 < q)
    (hn : n = K * q) (hb : b ^ 2 = 2 * η / n)
    (hF : |F - -(β ^ 2 / 4) * ((n : ℝ)⁻¹ * Y)| ≤ n * (N * b ^ 2 / 2))
    (hY : (n : ℝ)⁻¹ * |Y| ≤ N * ((n : ℝ)⁻¹ * (13 * q + 10 * K ^ 2) + B)) :
    |F| ≤ N * (η + β ^ 2 / 4 * (13 / K + 10 * K / q + B)) := by
  have hK' : (K : ℝ) ≠ 0 := by positivity
  have hq' : (q : ℝ) ≠ 0 := by positivity
  have hnR : (n : ℝ) = K * q := by simp [hn]
  have hn0 : (0 : ℝ) < n := by rw [hnR]; positivity
  have h3 : |-(β ^ 2 / 4) * ((n : ℝ)⁻¹ * Y)| ≤
      β ^ 2 / 4 * (N * ((n : ℝ)⁻¹ * (13 * q + 10 * K ^ 2) + B)) := by
    simp only [abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ β ^ 2 / 4),
      abs_of_pos (inv_pos.2 hn0)]
    exact mul_le_mul_of_nonneg_left hY (by positivity)
  have h4 : (n : ℝ)⁻¹ * (13 * q + 10 * K ^ 2) = 13 / K + 10 * K / q := by
    rw [hnR]
    field_simp
  have h5 : (n : ℝ) * (N * b ^ 2 / 2) = N * η := by
    rw [hb]
    field_simp
  rw [h4] at h3
  rw [h5] at hF
  linarith [abs_sub_abs_le_abs_sub F (-(β ^ 2 / 4) * ((n : ℝ)⁻¹ * Y))]

variable [DecidableEq V]

/-- The mean log-partition function of a spin glass with independent centred Gaussian couplings of
the variances `w e`, one for each unordered pair. -/
local notation "𝐅[" w "]" => ∫ z, Real.log (∫ x, Real.exp (characterEnergy edgeCharacter x fun e =>
  Real.sqrt (w e) * z e) ∂uniformOn (Set.univ : Set (V → ℤˣ)))
    ∂Measure.pi fun _ : Sym2 V => gaussianReal 0 1

/-- The comparison with a finite number `K * q` of levels. The theorem
`SpinGlasses.abs_integral_log_sub_le_of_diagonalization` is the limit `q → ∞`. -/
private theorem abs_integral_log_sub_le_of_levels {w : Sym2 V → ℝ} (h0 : ∀ e, 0 ≤ w e)
    (h1 : ∀ i, ∑ j, w s(i, j) = 1)
    (htr : ∀ i j, ∃ π : Equiv.Perm V, π i = j ∧ ∀ e : Sym2 V, w (e.map π) = w e)
    (hU : U * Uᵀ = 1) (hU' : Uᵀ * U = 1)
    (hA : (Matrix.of fun i j => w s(i, j)) = U * Matrix.diagonal l * Uᵀ) (β : ℝ) {η : ℝ}
    (hη : 0 < η) {K q : ℕ} (hK : 0 < K) (hq : 0 < q) {B : ℝ}
    (hB : ∀ u : m → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ 5 * K ^ 2 / (2 * η)) →
      ∑ i, u i ≤ Fintype.card V → ∑ i, |l i| * u i ≤ B * Fintype.card V) :
    |𝐅[fun e => β ^ 2 * w e] - 𝐅[fun _ => β ^ 2 * (Fintype.card V : ℝ)⁻¹]| ≤
      Fintype.card V * (η + β ^ 2 / 4 * (13 / K + 10 * K / q + B)) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have h (e : Sym2 V) : w e = (Fintype.card V : ℝ)⁻¹ := e.ind fun a => isEmptyElim a
    simp only [h, sub_self, abs_zero, Fintype.card_eq_zero, Nat.cast_zero, zero_mul, le_refl]
  set n := K * q with hn
  have hn0 : 0 < n := Nat.mul_pos hK hq
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hb2 : √(2 * η / n) ^ 2 = 2 * η / n := Real.sq_sqrt (by positivity)
  obtain ⟨P, hP1, hP, hF, hpsd, ⟨S, hS, hSs, hSW⟩, hsym⟩ := exists_overlap_interpolation
    (ρ := uniformOn (Set.univ : Set (V → ℤˣ))) (χ := edgeCharacter)
    (s := fun v => Pi.evalMonoidHom (fun _ : V => ℤˣ) v) (fun _ => measurable_of_finite _)
    (fun _ => measurable_of_finite _) hn hq hK (b := √(2 * η / n)) (by positivity)
    (w₀ := fun _ => β ^ 2 * (Fintype.card V : ℝ)⁻¹) (w₁ := fun e => β ^ 2 * w e)
    (fun _ => by positivity) (fun e => mul_nonneg (sq_nonneg β) (h0 e))
  simp only [Pi.evalMonoidHom_apply] at hP hpsd hSW
  obtain ⟨v₀⟩ := hV
  set p : Fin n → ℝ := fun i => P i fun x => ((x v₀ : ℤ) : ℝ) with hp
  have hpv (i : Fin n) (v : V) : P i (fun x => ((x v : ℤ) : ℝ)) = p i := by
    obtain ⟨π, hπ, hwπ⟩ := htr v₀ v
    have h := hsym (g := fun x a => x (π a)) (πJ := Sym2.equivCongr π) (πκ := π)
      (Equiv.measurePreserving_uniformOn_univ (Equiv.arrowCongr π.symm (Equiv.refl _))
        (measurable_of_finite _)) ⟨(Equiv.arrowCongr π.symm (Equiv.refl ℤˣ)).injective,
          measurable_of_finite _, fun _ _ => (Set.toFinite _).measurableSet⟩
      (fun e x => by induction e with | _ a b => simp [edgeCharacter]) (fun _ _ => rfl)
      (fun _ => rfl) (fun e => by simp [hwπ]) i fun x => ((x v₀ : ℤ) : ℝ)
    simpa [hπ] using h
  simp only [hpv] at hpsd hSW
  rw [interpolation_term_eq h1 β hn0.ne' (p := p)
    (M := fun i a b => P i fun x => ((x a : ℤ) : ℝ) * ((x b : ℤ) : ℝ))
    (Q := fun i e => P i fun x => ((edgeCharacter e x : ℤ) : ℝ))
    (fun i a b => congrArg (P i) (funext fun x => by simp [edgeCharacter]))
    fun i a => (congrArg (P i) (funext fun x => by simp [edgeCharacter])).trans (hP1 i)] at hF
  have h2 := abs_sum_sub_inv_card_mul_le hU hU' hA (fun i j => h0 _) h1
    (Matrix.posSemidef_sum _ fun i _ => hpsd i) hS (by positivity) hnR hSW (fun a => ?_) hSs
    (fun u hu => hB u fun i => ⟨(hu i).1, (hu i).2.trans_eq ?_⟩)
  · simp only [Matrix.sum_apply, Matrix.of_apply] at h2
    exact abs_le_of_abs_sub_le hK hq hn hb2 hF h2
  · simp only [Matrix.sum_apply, Matrix.of_apply, Int.cast_units_mul_self, hP1]
    refine (Finset.sum_le_sum fun i _ => sub_le_self _ (mul_self_nonneg _)).trans_eq (by simp)
  · rw [hb2]
    field_simp

/-- **The comparison with the Sherrington–Kirkpatrick model, for general variances.** Consider a
spin glass on `N` spins with independent centred Gaussian couplings, one for each unordered pair
`e`, with the variances `β² w e`. Let `w ≥ 0`, let the rows of the matrix `w` have the sum `1`, and
let the permutations that preserve `w` act transitively. Then the mean of the logarithm of its
partition function differs from the one with all variances equal to `β² / N` by at most
`N (η + β² / 4 (13 / K + B))`. Here `η > 0` and `K ≥ 1` are free parameters, and `B` is a bound for
the weighted averages `N⁻¹ ∑ i, |l i| u i` of the eigenvalues `l` of the matrix `w` over all weights
`0 ≤ u i ≤ 5 K² / (2 η)` with `∑ i, u i ≤ N`. The bound is small if most of the eigenvalues are
small. -/
theorem abs_integral_log_sub_le_of_diagonalization {w : Sym2 V → ℝ} (h0 : ∀ e, 0 ≤ w e)
    (h1 : ∀ i, ∑ j, w s(i, j) = 1)
    (htr : ∀ i j, ∃ π : Equiv.Perm V, π i = j ∧ ∀ e : Sym2 V, w (e.map π) = w e)
    (hU : U * Uᵀ = 1) (hU' : Uᵀ * U = 1)
    (hA : (Matrix.of fun i j => w s(i, j)) = U * Matrix.diagonal l * Uᵀ) (β : ℝ) {η : ℝ}
    (hη : 0 < η) {K : ℕ} (hK : 0 < K) {B : ℝ}
    (hB : ∀ u : m → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ 5 * K ^ 2 / (2 * η)) →
      ∑ i, u i ≤ Fintype.card V → ∑ i, |l i| * u i ≤ B * Fintype.card V) :
    |𝐅[fun e => β ^ 2 * w e] - 𝐅[fun _ => β ^ 2 * (Fintype.card V : ℝ)⁻¹]| ≤
      Fintype.card V * (η + β ^ 2 / 4 * (13 / K + B)) := by
  have h2 : Filter.Tendsto (fun q : ℕ => (Fintype.card V : ℝ) * (η + β ^ 2 / 4 *
      (13 / K + 10 * K / q + B))) Filter.atTop
        (nhds (Fintype.card V * (η + β ^ 2 / 4 * (13 / K + 0 + B)))) :=
    ((((tendsto_const_div_atTop_nhds_zero_nat (10 * (K : ℝ))).const_add _).add_const B).const_mul
      _ |>.const_add η).const_mul _
  rw [add_zero] at h2
  exact ge_of_tendsto h2 (Filter.eventually_atTop.2 ⟨1, fun q hq =>
    abs_integral_log_sub_le_of_levels h0 h1 htr hU hU' hA β hη hK hq hB⟩)

/-- **The comparison in terms of the powers of the matrix `w`**: the constant `B` of
`SpinGlasses.abs_integral_log_sub_le_of_diagonalization` for the exponent `2 k` of Hölder's
inequality. The numbers `η > 0`, `K ≥ 1` and `k ≥ 1` are free parameters. If `w` is the transition
matrix of a random walk, then `N⁻¹ tr (w ^ (2 k))` is its return probability after `2 k` steps. -/
theorem abs_integral_log_sub_le_trace_pow {w : Sym2 V → ℝ} (h0 : ∀ e, 0 ≤ w e)
    (h1 : ∀ i, ∑ j, w s(i, j) = 1)
    (htr : ∀ i j, ∃ π : Equiv.Perm V, π i = j ∧ ∀ e : Sym2 V, w (e.map π) = w e)
    (β : ℝ) {η : ℝ} (hη : 0 < η) {K k : ℕ} (hK : 0 < K) (hk : 0 < k) :
    |𝐅[fun e => β ^ 2 * w e] - 𝐅[fun _ => β ^ 2 * (Fintype.card V : ℝ)⁻¹]| ≤
      Fintype.card V * (η + β ^ 2 / 4 * (13 / K + (5 * K ^ 2 / (2 * η) *
        (((Matrix.of fun i j => w s(i, j)) ^ (2 * k)).trace / Fintype.card V)) ^
          ((2 * k : ℕ) : ℝ)⁻¹)) := by
  obtain ⟨U, l, hU, hU', hA⟩ := Matrix.IsSymm.exists_orthogonal_diagonalization
    (A := Matrix.of fun i j => w s(i, j)) (by ext i j; simp [Sym2.eq_swap])
  refine abs_integral_log_sub_le_of_diagonalization h0 h1 htr hU hU' hA β hη hK fun u hu hs => ?_
  have hp : (1 : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * k)
  have h2 := Finset.sum_mul_le_rpow_mul_rpow_of_le Finset.univ hp
    (fun i _ => abs_nonneg (l i)) (fun i _ => hu i) hs
  simp only [mul_comm (u _)] at h2
  have h3 : ∑ i, |l i| ^ ((2 * k : ℕ) : ℝ) =
      ((Matrix.of fun i j => w s(i, j)) ^ (2 * k)).trace := by
    rw [Matrix.trace_pow_eq_of_diagonalization hU hU' hA]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Real.rpow_natCast, (even_two_mul k).pow_abs]
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  have hN : (0 : ℝ) < Fintype.card V := by positivity
  have h4 : 0 ≤ ∑ i, |l i| ^ ((2 * k : ℕ) : ℝ) := Finset.sum_nonneg fun i _ => by positivity
  refine h2.trans_eq ?_
  rw [← h3, ← mul_div_assoc, Real.div_rpow (by positivity) hN.le]
  simp only [Real.rpow_sub hN, Real.rpow_one]
  ring

/-- The choice `η = t` and `K = ⌈1 / t⌉` in the bound for the free energies. -/
private theorem ceil_term_add_sqrt_term_le {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    13 / (⌈t⁻¹⌉₊ : ℝ) + (5 * (⌈t⁻¹⌉₊ : ℝ) ^ 2 / (2 * t) * t ^ 5) ^ (((2 * 1 : ℕ) : ℝ)⁻¹) ≤
      16 * t := by
  have hK : t⁻¹ ≤ ⌈t⁻¹⌉₊ := Nat.le_ceil _
  have hK' : (⌈t⁻¹⌉₊ : ℝ) < t⁻¹ + 1 := Nat.ceil_lt_add_one (by positivity)
  set K : ℝ := (⌈t⁻¹⌉₊ : ℝ) with hKdef
  have hK0 : 0 < K := (inv_pos.2 ht).trans_le hK
  -- the number `r = K t` lies in `[1, 2]`
  set r := K * t with hr
  have hr1 : 1 ≤ r := (inv_le_iff_one_le_mul₀ ht).1 hK
  have hr2 : r ≤ 2 := by
    have h := mul_le_mul_of_nonneg_right hK'.le ht.le
    rw [add_mul, inv_mul_cancel₀ ht.ne'] at h
    linarith
  have h1 : 13 / K = 13 * t / r := by
    rw [hr]
    field_simp
  have h2 : (5 * K ^ 2 / (2 * t) * t ^ 5) ^ (((2 * 1 : ℕ) : ℝ)⁻¹) ≤ 1.6 * r * t := by
    rw [show (((2 * 1 : ℕ) : ℝ))⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h : 5 * K ^ 2 / (2 * t) * t ^ 5 = 2.5 * (r * t) ^ 2 := by
      rw [hr]
      field_simp
      norm_num
    rw [h]
    nlinarith [sq_nonneg (r * t)]
  have h3 : 13 / r + 1.6 * r ≤ 16 := by
    rw [div_add' _ _ _ (by positivity), div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 hr1) (sub_nonneg.2 hr2)]
  calc 13 / K + (5 * K ^ 2 / (2 * t) * t ^ 5) ^ (((2 * 1 : ℕ) : ℝ)⁻¹) ≤
        13 * t / r + 1.6 * r * t := by
        rw [h1]
        gcongr
    _ = (13 / r + 1.6 * r) * t := by ring
    _ ≤ 16 * t := mul_le_mul_of_nonneg_right h3 ht.le

omit [DecidableEq V] in
/-- **The comparison with the Sherrington–Kirkpatrick model in terms of the sums of the squared
variances.** Consider a spin glass on `N` spins with independent centred Gaussian couplings of the
variances `β² w e`. Let `w ≥ 0`, let the rows of the matrix `w` have the sum `1`, and let the
permutations that preserve `w` act transitively. If the squares of the entries of a row of `w` have
a sum of at most `s`, then the mean of the logarithm of the partition function differs from the one
with all variances equal to `β² / N` by at most `N (1 + 4 β²) s ^ (1 / 5)`. -/
theorem abs_integral_log_sub_le_rpow_sum_sq {w : Sym2 V → ℝ} (h0 : ∀ e, 0 ≤ w e)
    (h1 : ∀ i, ∑ j, w s(i, j) = 1)
    (htr : ∀ i j, ∃ π : Equiv.Perm V, π i = j ∧ ∀ e : Sym2 V, w (e.map π) = w e)
    {s : ℝ} (hs : ∀ i, ∑ j, w s(i, j) ^ 2 ≤ s) (β : ℝ) :
    |𝐅[fun e => β ^ 2 * w e] - 𝐅[fun _ => β ^ 2 * (Fintype.card V : ℝ)⁻¹]| ≤
      Fintype.card V * ((1 + 4 * β ^ 2) * s ^ (1 / 5 : ℝ)) := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · have h (e : Sym2 V) : w e = (Fintype.card V : ℝ)⁻¹ := e.ind fun a => isEmptyElim a
    simp only [h, sub_self, abs_zero, Fintype.card_eq_zero, Nat.cast_zero, zero_mul, le_refl]
  have hN : (0 : ℝ) < Fintype.card V := by positivity
  -- the mean `a` of the sums over the rows lies in `(0, 1]`
  set a : ℝ := (∑ i, ∑ j, w s(i, j) ^ 2) / Fintype.card V with ha
  have hw1 (i j : V) : w s(i, j) ≤ 1 :=
    h1 i ▸ Finset.single_le_sum (f := fun j => w s(i, j)) (fun j _ => h0 _) (Finset.mem_univ j)
  have hrow (i : V) : ∑ j, w s(i, j) ^ 2 ≤ 1 := h1 i ▸ Finset.sum_le_sum fun j _ => by
    simpa [sq] using mul_le_mul_of_nonneg_left (hw1 i j) (h0 s(i, j))
  have hmean {c : ℝ} (hc : ∀ i, ∑ j, w s(i, j) ^ 2 ≤ c) : a ≤ c := by
    rw [ha, div_le_iff₀ hN]
    exact (Finset.sum_le_sum fun i _ => hc i).trans_eq (by simp [mul_comm])
  have ha0 : 0 < a := by
    refine div_pos (Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty) hN
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((h1 i).trans_ne one_ne_zero)
    exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨j, Finset.mem_univ j, by positivity⟩
  set t : ℝ := a ^ (1 / 5 : ℝ) with ht
  have ht0 : 0 < t := by positivity
  have ht5 : t ^ 5 = a := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul ha0.le]
    norm_num
  have h := abs_integral_log_sub_le_trace_pow h0 h1 htr β ht0 (Nat.ceil_pos.2 (inv_pos.2 ht0))
    one_pos
  have htrace : ((Matrix.of fun i j => w s(i, j)) ^ (2 * 1)).trace / Fintype.card V = t ^ 5 := by
    rw [ht5, ha, mul_one, sq]
    refine congrArg (· / _) (Finset.sum_congr rfl fun i _ => ?_)
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, sq]
    exact Finset.sum_congr rfl fun j _ => by rw [Sym2.eq_swap (a := j)]
  rw [htrace] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hN.le)
  calc _ ≤ t + β ^ 2 / 4 * (16 * t) := by
        gcongr
        exact ceil_term_add_sqrt_term_le ht0
          (Real.rpow_le_one ha0.le (hmean hrow) (by norm_num))
    _ = (1 + 4 * β ^ 2) * t := by ring
    _ ≤ (1 + 4 * β ^ 2) * s ^ (1 / 5 : ℝ) := by
        gcongr
        exact Real.rpow_le_rpow ha0.le (hmean hs) (by norm_num)

end SpinGlasses
