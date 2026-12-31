/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Combinatorics.SimpleGraph.BoxPi
public import LeanMachineLearning.SpinGlasses.EdwardsAnderson.FreeEnergy
import LeanMachineLearning.ForMathlib.Algebra.Order.BigOperators.BoundedWeights
import LeanMachineLearning.ForMathlib.Combinatorics.ProductHoeffding
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.OrthogonalDiagonalization
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.PiProduct
import LeanMachineLearning.SpinGlasses.EdwardsAnderson.CompleteGraphComparison
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The Edwards–Anderson model on a Cartesian product of many graphs

The adjacency matrix of a Cartesian product of `D` graphs is a sum of `D` commuting matrices, one
for each factor, and its eigenvalues are sums of eigenvalues of the factors. By Hoeffding's
inequality most of these sums are of the order `√D`, while the degree is of the order `D`. This
gives a better bound for the distance to the Sherrington–Kirkpatrick model than the degree alone.
The discrete torus of dimension `D` is an example.

## Main results

* `SpinGlasses.abs_edwardsAndersonFreeEnergy_boxPi_sub_top_le`: the bound
  `(1 + 6 β²) √(log D / D)`.

## References

* [E. Marinari, J.-C. Mourrat, G. Parisi, *The Edwards-Anderson model in large dimension*,
  arXiv:2612.39737, 2026], Theorem 1.3 and Proposition 5.5, for powers of one graph.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace SpinGlasses

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]
  [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)] {G : ∀ i, SimpleGraph (α i)}
  [Fintype (SimpleGraph.boxPi G).edgeSet]

omit [∀ i, Nonempty (α i)] [Fintype (SimpleGraph.boxPi G).edgeSet] in
/-- **The eigenvalues of the normalized adjacency matrix of a Cartesian product** of regular graphs
of the degree `z ≥ 1` are the averages `n⁻¹ ∑ i, l i (k i)` of eigenvalues `l i (k i)` of the
normalized adjacency matrices of the `n` factors. The numbers `l i k` lie in `[-1, 1]` and have the
sum zero. -/
private theorem exists_diagonalization_boxPi [Nonempty ι] [∀ i, DecidableRel (G i).Adj]
    [DecidableRel (SimpleGraph.boxPi G).Adj] {z : ℕ} (hd : ∀ i, (G i).IsRegularOfDegree z)
    (hz : 0 < z) : ∃ (U : Matrix (∀ i, α i) (∀ i, α i) ℝ) (l : ∀ i, α i → ℝ), U * Uᵀ = 1 ∧
      (∀ i k, |l i k| ≤ 1) ∧ (∀ i, ∑ k, l i k = 0) ∧
      ((Fintype.card ι * z : ℕ) : ℝ)⁻¹ • (SimpleGraph.boxPi G).adjMatrix ℝ =
        U * Matrix.diagonal (fun k => (Fintype.card ι : ℝ)⁻¹ * ∑ i, l i (k i)) * Uᵀ := by
  have hz' : (z : ℝ) ≠ 0 := by positivity
  choose U l hU hU' hA using fun i => Matrix.IsSymm.exists_orthogonal_diagonalization
    (A := (z : ℝ)⁻¹ • (G i).adjMatrix ℝ)
    (by simp [Matrix.IsSymm, SimpleGraph.transpose_adjMatrix])
  have hl (i : ι) (k : α i) : |l i k| ≤ 1 := by
    refine Matrix.abs_le_one_of_diagonalization (hU' i) (hA i) (fun a b => ?_) (fun a => ?_) k
    · by_cases h : (G i).Adj a b <;> simp [SimpleGraph.adjMatrix_apply, h]
    · have h := hd i a
      rw [← (G i).card_neighborFinset_eq_degree, (G i).neighborFinset_eq_filter] at h
      simp [SimpleGraph.adjMatrix_apply, Finset.sum_ite, h, hz']
  have hl0 (i : ι) : ∑ k, l i k = 0 := by
    have h := Matrix.trace_pow_eq_of_diagonalization (hU i) (hU' i) (hA i) 1
    simpa using h.symm
  refine ⟨_, l, Matrix.piProd_mul_transpose_eq_one hU, hl, hl0, ?_⟩
  have h := Matrix.sum_prod_ite_eq_piProd_mul_diagonal hU (l := fun i k => z * l i k)
    (A := fun i => (G i).adjMatrix ℝ) fun i => by
      have h2 : Matrix.diagonal (fun k => (z : ℝ) * l i k) = (z : ℝ) • Matrix.diagonal (l i) := by
        rw [← Matrix.diagonal_smul]
        rfl
      rw [h2, Matrix.mul_smul, Matrix.smul_mul]
      rw [← hA i, smul_inv_smul₀ hz']
  have h3 : (SimpleGraph.boxPi G).adjMatrix ℝ = _ :=
    (Matrix.ext fun x y => SimpleGraph.adjMatrix_boxPi_apply ℝ G x y).trans h
  have h4 : (fun k : ∀ i, α i => (Fintype.card ι : ℝ)⁻¹ * ∑ i, l i (k i)) =
      ((Fintype.card ι * z : ℕ) : ℝ)⁻¹ • fun k => ∑ i, (z : ℝ) * l i (k i) := by
    ext k
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, Nat.cast_mul]
    field_simp
  simp only [h3, h4, Matrix.diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]

/-- **The comparison for a Cartesian product with free parameters.** Let `G i` be `D ≥ 1`
vertex-transitive graphs that are regular of the same degree `z ≥ 1`. By Hoeffding's inequality,
only a proportion `2 exp (- D ρ² / 2)` of the eigenvalues of the normalized adjacency matrix of the
product is larger than `ρ` in absolute value. The numbers `η > 0`, `ρ ≥ 0` and `K ≥ 1` can be
chosen. -/
theorem abs_edwardsAndersonFreeEnergy_boxPi_sub_top_le_exp [Nonempty ι]
    (hG : ∀ i, (G i).IsVertexTransitive) [∀ i, DecidableRel (G i).Adj] {z : ℕ}
    (hd : ∀ i, (G i).IsRegularOfDegree z) (hz : 0 < z) (β : ℝ) {η ρ : ℝ} (hη : 0 < η)
    (hρ : 0 ≤ ρ) {K : ℕ} (hK : 0 < K) :
    |edwardsAndersonFreeEnergy (SimpleGraph.boxPi G) (gaussianReal 0 1)
        (β / √(Fintype.card ι * z)) -
      edwardsAndersonFreeEnergy (⊤ : SimpleGraph (∀ i, α i)) (gaussianReal 0 1)
        (β / √(Fintype.card (∀ i, α i)))| ≤
        η + β ^ 2 / 4 * (13 / K + (ρ + 5 * K ^ 2 / η *
          Real.exp (-(Fintype.card ι * ρ ^ 2 / 2)))) := by
  classical
  have hD : (0 : ℝ) < Fintype.card ι := by positivity
  obtain ⟨U, l, hU, hl, hl0, hdiag⟩ := exists_diagonalization_boxPi hd hz
  have hreg : (SimpleGraph.boxPi G).IsRegularOfDegree (Fintype.card ι * z) := by
    simpa using SimpleGraph.isRegularOfDegree_boxPi hd
  have h := abs_edwardsAndersonFreeEnergy_sub_top_le_of_diagonalization
    (SimpleGraph.isVertexTransitive_boxPi hG) hreg (Nat.mul_pos Fintype.card_pos hz)
    hU (mul_eq_one_comm.1 hU) hdiag β hη hK
    (B := ρ + 5 * K ^ 2 / η * Real.exp (-(Fintype.card ι * ρ ^ 2 / 2))) fun u hu hs => ?_
  · simpa only [Nat.cast_mul] using h
  have hla (k : ∀ i, α i) : |(Fintype.card ι : ℝ)⁻¹ * ∑ i, l i (k i)| ≤ 1 := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hD), inv_mul_le_iff₀ hD]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hl i _).trans_eq ?_)
    simp
  refine (Finset.sum_mul_le_add_mul_card _ (fun k _ => hla k) (fun k _ => hu k) hs hρ).trans ?_
  have h5 := Fintype.card_filter_lt_abs_sum_le hl hl0 hρ
  have h6 (k : ∀ i, α i) : ρ < |(Fintype.card ι : ℝ)⁻¹ * ∑ i, l i (k i)| ↔
      Fintype.card ι * ρ < |∑ i, l i (k i)| := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hD), lt_inv_mul_iff₀ hD]
  simp only [h6]
  refine (add_le_add_right (mul_le_mul_of_nonneg_left h5 (by positivity)) _).trans_eq ?_
  field_simp

/-- **The Edwards–Anderson model on a Cartesian product of many graphs.** Let `G i` be `D ≥ 3`
vertex-transitive graphs, possibly different ones, which are regular of the same degree `z ≥ 1`.
Then for every `β` the free energy of the Edwards–Anderson model on their Cartesian product at
`β / √(D z)` differs from the free energy of the Sherrington–Kirkpatrick model with the same number
of spins by at most `(1 + 6 β²) √(log D / D)`. The bound does not depend on the size of the factors.
-/
theorem abs_edwardsAndersonFreeEnergy_boxPi_sub_top_le (hι : 3 ≤ Fintype.card ι)
    (hG : ∀ i, (G i).IsVertexTransitive) [∀ i, DecidableRel (G i).Adj] {z : ℕ}
    (hd : ∀ i, (G i).IsRegularOfDegree z) (hz : 0 < z) (β : ℝ) :
    |edwardsAndersonFreeEnergy (SimpleGraph.boxPi G) (gaussianReal 0 1)
        (β / √(Fintype.card ι * z)) -
      edwardsAndersonFreeEnergy (⊤ : SimpleGraph (∀ i, α i)) (gaussianReal 0 1)
        (β / √(Fintype.card (∀ i, α i)))| ≤
        (1 + 6 * β ^ 2) * √(Real.log (Fintype.card ι) / Fintype.card ι) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hD3 : (3 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hι
  set D : ℝ := (Fintype.card ι : ℝ)
  have hD : 0 < D := by linarith
  have hlog : 1 ≤ Real.log D := by
    rw [Real.le_log_iff_exp_le hD]
    linarith [Real.exp_one_lt_d9]
  set r := √D with hr
  have hr2 : r ^ 2 = D := Real.sq_sqrt hD.le
  have hr0 : 0 < r := Real.sqrt_pos.2 hD
  have hr1 : 1.73 ≤ r := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  set s := √(Real.log D / D) with hs
  have hrs : r⁻¹ ≤ s := by
    rw [hr, ← Real.sqrt_inv]
    exact Real.sqrt_le_sqrt (by rw [inv_eq_one_div]; gcongr)
  set K := ⌈r⌉₊
  have hK : 0 < K := Nat.ceil_pos.2 hr0
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hKr : (K : ℝ)⁻¹ ≤ r⁻¹ := inv_anti₀ hr0 (Nat.le_ceil r)
  have hK2 : (K : ℝ) ≤ 1.58 * r := by linarith [Nat.ceil_lt_add_one hr0.le]
  have h := abs_edwardsAndersonFreeEnergy_boxPi_sub_top_le_exp hG hd hz β (inv_pos.2 hK0)
    (ρ := √6 * s) (by positivity) hK
  refine h.trans ?_
  have h1 : Real.exp (-(D * (√6 * s) ^ 2 / 2)) = (r ^ 6)⁻¹ := by
    have h2 : D * (√6 * s) ^ 2 / 2 = 3 * Real.log D := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), hs, Real.sq_sqrt (by positivity)]
      field_simp
      norm_num
    have h3 : Real.exp (3 * Real.log D) = D ^ 3 := by
      simpa [Real.exp_log hD] using Real.exp_natCast_mul 3 (Real.log D)
    rw [h2, Real.exp_neg, h3, ← hr2]
    ring
  have h3 : 5 * (K : ℝ) ^ 2 / (K : ℝ)⁻¹ * (r ^ 6)⁻¹ ≤ 20 / 3 * r⁻¹ := by
    have h4 : (K : ℝ) ^ 3 ≤ 4 * r ^ 3 := by
      refine (pow_le_pow_left₀ hK0.le hK2 3).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    calc 5 * (K : ℝ) ^ 2 / (K : ℝ)⁻¹ * (r ^ 6)⁻¹ = 5 * (K : ℝ) ^ 3 * (r ^ 6)⁻¹ := by field_simp
      _ ≤ 5 * (4 * r ^ 3) * (r ^ 6)⁻¹ := by gcongr
      _ = 20 * (D⁻¹ * r⁻¹) := by rw [← hr2]; field_simp; norm_num
      _ ≤ 20 * (3⁻¹ * r⁻¹) := by gcongr
      _ = _ := by ring
  have h6 : √6 ≤ 2.5 := Real.sqrt_le_iff.2 (by norm_num)
  have h7 : √6 * s ≤ 2.5 * s := mul_le_mul_of_nonneg_right h6 (by positivity)
  rw [h1, div_eq_mul_inv 13]
  have h8 : 13 * (K : ℝ)⁻¹ + (√6 * s + 5 * (K : ℝ) ^ 2 / (K : ℝ)⁻¹ * (r ^ 6)⁻¹) ≤ 24 * s := by
    linarith [Real.sqrt_nonneg (Real.log D / D)]
  linarith [mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ β ^ 2 / 4)]

end SpinGlasses
