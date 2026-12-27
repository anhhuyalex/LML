/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.Algebra.BigOperators.Finset.SumComm

/-!
# Sums over pairs of symmetric neighbourhoods

Let `N` and `M` be symmetric families of neighbourhoods in a finite type, with at most `D` and `K`
elements. In the sum of `b i + b j + b l` over all `i`, `j ∈ N i` and `l ∈ M i`, every value of `b`
is counted at most `3 D K` times. For one family and pairs see Tau Ceti's
`Finset.sum_sum_add_le_of_symm`.

## Main results

* `Finset.sum_sum_sum_add_add_le_of_symm`

## References

* L. H. Y. Chen and Q.-M. Shao, *Normal approximation under local dependence*, Ann. Probab. 32
  (2004), 1985–2028, where such sums bound the error terms.
-/

public section

namespace Finset

variable {ι R : Type*} [Fintype ι] [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
  {N M : ι → Finset ι} {D K : ℕ} {b : ι → R}

/-- The sum of `b j` over all pairs with `j ∈ N i` is at most `D ∑ b i`, for symmetric
neighbourhoods `N i` with at most `D` elements. -/
theorem sum_sum_le_of_symm (hN : ∀ i j, j ∈ N i ↔ i ∈ N j) (hD : ∀ i, (N i).card ≤ D)
    (hb : ∀ i, 0 ≤ b i) : ∑ i, ∑ j ∈ N i, b j ≤ D * ∑ i, b i := by
  rw [sum_sum_eq_sum_card_nsmul_of_symm hN, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.mono_cast (hD i)) (hb i)

/-- For symmetric neighbourhoods `N i` and `M i` with at most `D` and `K` elements, the sum of
`b i + b j + b l` over `j ∈ N i` and `l ∈ M i` is at most `3 D K ∑ b i`. -/
theorem sum_sum_sum_add_add_le_of_symm (hN : ∀ i j, j ∈ N i ↔ i ∈ N j)
    (hM : ∀ i j, j ∈ M i ↔ i ∈ M j) (hD : ∀ i, (N i).card ≤ D) (hK : ∀ i, (M i).card ≤ K)
    (hb : ∀ i, 0 ≤ b i) :
    ∑ i, ∑ j ∈ N i, ∑ l ∈ M i, (b i + b j + b l) ≤ 3 * (D * K * ∑ i, b i) := by
  have hD' (i : ι) : ((N i).card : R) ≤ D := Nat.mono_cast (hD i)
  have hK' (i : ι) : ((M i).card : R) ≤ K := Nat.mono_cast (hK i)
  have hD0 : (0 : R) ≤ D := Nat.cast_nonneg' D
  have hK0 : (0 : R) ≤ K := Nat.cast_nonneg' K
  have hstep (i : ι) : ∑ j ∈ N i, ∑ l ∈ M i, (b i + b j + b l) ≤
      D * (K * b i) + K * ∑ j ∈ N i, b j + D * ∑ l ∈ M i, b l := by
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    have h1 := hb i
    have h2 : 0 ≤ ∑ j ∈ N i, b j := sum_nonneg fun j _ ↦ hb j
    have h3 : 0 ≤ ∑ l ∈ M i, b l := sum_nonneg fun l _ ↦ hb l
    have h4 := hD' i
    have h5 := hK' i
    have h6 : 0 ≤ ((M i).card : R) * b i := mul_nonneg (Nat.cast_nonneg' _) h1
    gcongr
  refine (sum_le_sum fun i _ ↦ hstep i).trans ?_
  simp only [sum_add_distrib, ← mul_sum]
  calc _ ≤ D * (K * ∑ i, b i) + K * (D * ∑ i, b i) + D * (K * ∑ i, b i) := by
        gcongr
        · exact sum_sum_le_of_symm hN hD hb
        · exact sum_sum_le_of_symm hM hK hb
    _ = _ := by ring

end Finset
