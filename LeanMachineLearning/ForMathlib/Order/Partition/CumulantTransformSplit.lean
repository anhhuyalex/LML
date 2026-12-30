/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Order.Partition.BlockMatching
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.ComputeDegree
public import LeanMachineLearning.ForMathlib.Order.Partition.CumulantTransform

/-!
# The cumulant transform of a function that factors across a cut

If `f s = f (s ∩ A) * f (s \ A)` for every finite set `s`, and neither `A` nor its complement is
empty, then the cumulant transform of `f` vanishes on the whole type. This is the combinatorial part
of the fact that joint cumulants of independent groups of variables are zero.

## Main results

* `Finpartition.cumulantTransform_eq_zero_of_split`.

## References

* T. P. Speed, *Cumulants and partition lattices*, Austral. J. Statist. 25 (1983), 378-388.
-/

@[expose] public section

namespace Finpartition

variable {ι : Type*}

-- The alternating binomial sum `∑ m, (-1)^m * p.choose m * P(m)` vanishes, where
-- `P(m) = ∏_{j < p-1} (q + (j + 1) - m)`.
--
-- This is the finite-difference step: regard `P` as the evaluation at `m` of the polynomial
-- `∏ j < p-1, (C (q + (j + 1)) - X)`, which has degree at most `p - 1` and therefore degree
-- `< p` because `hp : 0 < p`.  Expanding the `p`-th forward difference at zero gives exactly
-- this alternating binomial sum (up to the harmless global sign `(-1)^p`).
private lemma partialMatching_finiteDifference_sum_eq_zero (p q : ℕ) (hp : 0 < p) :
    (∑ m ∈ Finset.range (p + 1),
      (-1 : ℤ) ^ m * (((p.choose m : ℕ) : ℤ) *
        ∏ j ∈ Finset.range (p - 1), (((q + (j + 1) : ℕ) : ℤ) - (m : ℤ)))) = 0 := by
  let P : ℕ → ℤ := fun m =>
    ∏ j ∈ Finset.range (p - 1), (((q + (j + 1) : ℕ) : ℤ) - (m : ℤ))
  have hFiniteDifference :
      (∑ m ∈ Finset.range (p + 1),
        (-1 : ℤ) ^ m * (((p.choose m : ℕ) : ℤ) * P m)) = 0 := by
    let Q : Polynomial ℤ :=
      ∏ j ∈ Finset.range (p - 1),
        (Polynomial.C (((q + (j + 1) : ℕ) : ℤ)) - Polynomial.X)
    have hQ_eval : ∀ m : ℕ, Q.eval (m : ℤ) = P m := fun m => by
      simp [Q, P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
    have hQ_degree : Q.natDegree < p := by
      have hdeg_le : Q.natDegree ≤ p - 1 := by
        calc
          Q.natDegree ≤
              ∑ j ∈ Finset.range (p - 1),
                (Polynomial.C (((q + (j + 1) : ℕ) : ℤ)) -
                  (Polynomial.X : Polynomial ℤ)).natDegree := by
            simpa [Q] using
              (Polynomial.natDegree_prod_le (Finset.range (p - 1)) fun j ↦
                Polynomial.C (((q + (j + 1) : ℕ) : ℤ)) - (Polynomial.X : Polynomial ℤ))
          _ ≤ ∑ _j ∈ Finset.range (p - 1), 1 :=
            Finset.sum_le_sum (fun j _ => by compute_degree)
          _ = p - 1 := by simp
      exact lt_of_le_of_lt hdeg_le (Nat.sub_lt hp Nat.zero_lt_one)
    have hsum_pminus :
        (∑ m ∈ Finset.range (p + 1),
          (((-1 : ℤ) ^ (p - m) * (((p.choose m : ℕ) : ℤ))) * P m)) = 0 := by
      simpa [hQ_eval, zsmul_eq_mul, mul_assoc,
        fwdDiff_iter_eq_sum_shift (1 : ℤ) Q.eval p (0 : ℤ)] using
        congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hQ_degree) (0 : ℤ)
    have hsign : ∀ m ∈ Finset.range (p + 1),
        (-1 : ℤ) ^ m = (-1 : ℤ) ^ p * (-1 : ℤ) ^ (p - m) := by
      intro m hm
      have hmul : (-1 : ℤ) ^ (p - m) * (-1 : ℤ) ^ m = (-1 : ℤ) ^ p := by
        rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
      have hsquare : (-1 : ℤ) ^ (p - m) * (-1 : ℤ) ^ (p - m) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]
        norm_num
      rw [← hmul, mul_right_comm, hsquare, one_mul]
    calc
      (∑ m ∈ Finset.range (p + 1),
        (-1 : ℤ) ^ m * (((p.choose m : ℕ) : ℤ) * P m))
          = ∑ m ∈ Finset.range (p + 1),
              (-1 : ℤ) ^ p *
                (((-1 : ℤ) ^ (p - m) * (((p.choose m : ℕ) : ℤ))) * P m) :=
            Finset.sum_congr rfl (fun m hm => by rw [hsign m hm]; ring)
      _ = 0 := by
            rw [← Finset.mul_sum, hsum_pminus, mul_zero]
  -- Unfold the local `P` to recover the stated (inline) form of the conclusion.
  simpa [P] using hFiniteDifference

-- The factorial core of the per-term rewrite: using `q.choose m * m! * (q-m)! = q!`
-- (`Nat.choose_mul_factorial_mul_factorial`) and
-- `(q-m)! * (q-m+1).ascFactorial (p-1) = (p+q-m-1)!`
-- (`Nat.factorial_mul_ascFactorial`), the product of the binomial coefficients and factorials
-- collapses to `q! * p.choose m * (q-m+1).ascFactorial (p-1)`.
private lemma partialMatching_factorial_formula (p q m : ℕ) (hp : 0 < p) (hm_le_q : m ≤ q) :
    p.choose m * q.choose m * m.factorial * (p + q - m - 1).factorial =
      q.factorial * (p.choose m * (q - m + 1).ascFactorial (p - 1)) := by
  calc
    p.choose m * q.choose m * m.factorial * (p + q - m - 1).factorial
        = p.choose m * (q.choose m * m.factorial * (q - m).factorial) *
            (q - m + 1).ascFactorial (p - 1) := by
          rw [← show (q - m).factorial * (q - m + 1).ascFactorial (p - 1) =
              (p + q - m - 1).factorial by
            rw [Nat.factorial_mul_ascFactorial (q - m) (p - 1)]
            congr 1
            omega]
          ring
    _ = p.choose m * q.factorial * (q - m + 1).ascFactorial (p - 1) := by
          rw [Nat.choose_mul_factorial_mul_factorial hm_le_q]
    _ = q.factorial * (p.choose m * (q - m + 1).ascFactorial (p - 1)) := by ring

-- Each summand of the original sum rewrites as
-- `q! * (-1)^(p+q-1) * ((-1)^m * p.choose m * P(m))`, with
-- `P(m) = ∏_{j < p-1} (q + (j+1) - m)`.
--
-- The rewrite uses `partialMatching_factorial_formula` to collapse the factorial part and the sign
-- identity `(-1)^(p+q-m-1) = (-1)^(p+q-1) * (-1)^m` (the two exponents differ by `m` modulo 2).
private lemma partialMatching_summand_eq (p q m : ℕ) (hp : 0 < p) (hq : 0 < q)
    (hpq : p ≤ q) (hm : m ∈ Finset.range (p + 1)) :
    (((((p.choose m) * (q.choose m) * m.factorial : ℕ) : ℤ) *
      ((-1 : ℤ) ^ (p + q - m - 1) *
        (((p + q - m - 1).factorial : ℕ) : ℤ)))) =
    ((q.factorial : ℕ) : ℤ) * (-1 : ℤ) ^ (p + q - 1) *
      ((-1 : ℤ) ^ m * (((p.choose m : ℕ) : ℤ) *
        ∏ j ∈ Finset.range (p - 1), (((q + (j + 1) : ℕ) : ℤ) - (m : ℤ)))) := by
  -- Here `m ≤ p ≤ q`, since `m ∈ range (p+1)`: the arithmetic side conditions for the factorial
  -- and sign rewrites below.
  have hm_le_q : m ≤ q := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)).trans hpq
  -- `P m` equals the rising factorial `(q - m + 1).ascFactorial (p - 1)`.
  have hP :
      (∏ j ∈ Finset.range (p - 1), (((q + (j + 1) : ℕ) : ℤ) - (m : ℤ))) =
        (((q - m + 1).ascFactorial (p - 1) : ℕ) : ℤ) := by
    simp only [Nat.ascFactorial_eq_prod_range, Nat.cast_prod]
    refine Finset.prod_congr rfl (fun j _ => by omega)
  -- Collapse the factorial part to `q! * p.choose m * (q-m+1).ascFactorial (p-1)` (in `ℤ`).
  have hfact_core_int :
      (((p.choose m * q.choose m * m.factorial : ℕ) : ℤ) *
        (((p + q - m - 1).factorial : ℕ) : ℤ)) =
        ((q.factorial : ℕ) : ℤ) *
          (((p.choose m : ℕ) : ℤ) *
            (((q - m + 1).ascFactorial (p - 1) : ℕ) : ℤ)) := by
    exact_mod_cast partialMatching_factorial_formula p q m hp hm_le_q
  -- Sign identity: the two exponents `p+q-m-1` and `p+q-1` differ by `m` modulo 2.
  have hsign :
      (-1 : ℤ) ^ (p + q - m - 1) =
        (-1 : ℤ) ^ (p + q - 1) * (-1 : ℤ) ^ m := by
    have hmul :
        (-1 : ℤ) ^ (p + q - m - 1) * (-1 : ℤ) ^ m =
          (-1 : ℤ) ^ (p + q - 1) := by
      rw [← pow_add, show p + q - m - 1 + m = p + q - 1 by omega]
    have hsquare : (-1 : ℤ) ^ m * (-1 : ℤ) ^ m = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    rw [← hmul, mul_assoc, hsquare, mul_one]
  rw [hP]
  calc
    (((((p.choose m) * (q.choose m) * m.factorial : ℕ) : ℤ) *
      ((-1 : ℤ) ^ (p + q - m - 1) *
        (((p + q - m - 1).factorial : ℕ) : ℤ))))
        = (-1 : ℤ) ^ (p + q - m - 1) *
            (((p.choose m * q.choose m * m.factorial : ℕ) : ℤ) *
              (((p + q - m - 1).factorial : ℕ) : ℤ)) := by ring
    _ = ((q.factorial : ℕ) : ℤ) * (-1 : ℤ) ^ (p + q - 1) *
          ((-1 : ℤ) ^ m *
            (((p.choose m : ℕ) : ℤ) *
              (((q - m + 1).ascFactorial (p - 1) : ℕ) : ℤ))) := by
          rw [hsign, hfact_core_int]
          ring

/-- Integer version of the partial-matching cancellation in the ordered case `p ≤ q`.

This helper isolates the real combinatorial work needed below.  The proof is intentionally written
as the standard finite-difference reduction: after defining
`P(m) = ∏_{j < p - 1} (q + (j + 1) - m)`, the factorial identities rewrite each summand as the
constant `q! * (-1)^(p + q - 1)` times
`(-1)^m * p.choose m * P(m)`.  The latter alternating binomial sum is the `p`-th forward
difference of a polynomial of degree `< p`, hence zero.  See Speed, "Cumulants and partition
lattices", Austral. J. Statist. 25 (1983), 378--388, and Mathlib's
`Polynomial.fwdDiff_iter_eq_zero_of_degree_lt` / `fwdDiff_iter_eq_sum_shift`. -/
private lemma partialMatching_mobius_coeff_sum_eq_zero_int_of_le
    (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (hpq : p ≤ q) :
    (∑ m ∈ Finset.range (p + 1),
      (((((p.choose m) * (q.choose m) * m.factorial : ℕ) : ℤ) *
        ((-1 : ℤ) ^ (p + q - m - 1) *
          (((p + q - m - 1).factorial : ℕ) : ℤ))))) = 0 := by
  let P : ℕ → ℤ := fun m =>
    ∏ j ∈ Finset.range (p - 1), (((q + (j + 1) : ℕ) : ℤ) - (m : ℤ))
  calc
    (∑ m ∈ Finset.range (p + 1),
      (((((p.choose m) * (q.choose m) * m.factorial : ℕ) : ℤ) *
        ((-1 : ℤ) ^ (p + q - m - 1) *
          (((p + q - m - 1).factorial : ℕ) : ℤ)))))
        = ∑ m ∈ Finset.range (p + 1),
            ((q.factorial : ℕ) : ℤ) * (-1 : ℤ) ^ (p + q - 1) *
              ((-1 : ℤ) ^ m * (((p.choose m : ℕ) : ℤ) * P m)) :=
          Finset.sum_congr rfl (fun m hm => by
            simpa [P] using partialMatching_summand_eq p q m hp hq hpq hm)
    _ = 0 := by
          rw [← Finset.mul_sum,
            show (∑ m ∈ Finset.range (p + 1),
                (-1 : ℤ) ^ m * (((p.choose m : ℕ) : ℤ) * P m)) = 0 by
              simpa [P] using partialMatching_finiteDifference_sum_eq_zero p q hp,
            mul_zero]

-- Integer-valued version of `partialMatching_mobius_coeff_sum_eq_zero` for arbitrary `p, q`.
--
-- The summand is symmetric in `p` and `q`, so `le_total` reduces the claim to the ordered helper
-- `partialMatching_mobius_coeff_sum_eq_zero_int_of_le`; in the `q ≤ p` branch the two traces are
-- swapped, since `simp` rewrites the summand by commutativity of `min`, addition, and
-- multiplication.
private lemma partialMatching_mobius_coeff_sum_eq_zero_int
    (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    (∑ m ∈ Finset.range (Nat.min p q + 1),
      (((((p.choose m) * (q.choose m) * m.factorial : ℕ) : ℤ) *
        ((-1 : ℤ) ^ (p + q - m - 1) *
          (((p + q - m - 1).factorial : ℕ) : ℤ))))) = 0 := by
  rcases le_total p q with hpq | hqp
  · -- Now `Nat.min p q = p`, so the range is `0, ..., p`; use the ordered integer helper.
    simpa [Nat.min_eq_left hpq] using
      partialMatching_mobius_coeff_sum_eq_zero_int_of_le p q hp hq hpq
  · -- The case `q ≤ p` is identical after swapping the two traces: the summand is symmetric in
    -- `p` and `q` (commutativity of `Nat.min`, addition, and multiplication).
    simpa [Nat.min_eq_right hqp, Nat.add_comm, mul_comm, mul_assoc] using
      partialMatching_mobius_coeff_sum_eq_zero_int_of_le q p hq hp hqp

/-- The signed Möbius coefficient of a non-trivial two-sided partial-matching fiber is zero.

For fixed nonempty traces with `p` left blocks and `q` right blocks, a partition in the fiber is
obtained by choosing a partial matching of size `m`.  This gives
`p.choose m * q.choose m * m.factorial` gluings and `p + q - m` blocks, hence the coefficient below.

Informal proof.  By symmetry assume `p ≤ q`.  Put `N = p + q` and factor the `m`-th summand as
`q! * (-1)^(N-1) * (-1)^m * p.choose m * P(m)`, where
`P(X) = ∏ j = 1..p-1 (q - X + j)` has degree `< p`.  The remaining sum is
`∑ m = 0..p, (-1)^m * p.choose m * P(m)`, which is (up to the harmless global sign) the `p`-th
forward difference of `P` at `0`; it vanishes because a `p`-th finite difference annihilates
polynomials of degree `< p`.  This is the standard finite-difference proof of the partition-lattice
fiber cancellation used in Speed, "Cumulants and partition lattices", Austral. J. Statist. 25
(1983), 378--388; see also Mathlib's `Polynomial.fwdDiff_iter_eq_zero_of_degree_lt` in
`Mathlib/Algebra/Group/ForwardDiff.lean`. -/
private lemma partialMatching_mobius_coeff_sum_eq_zero {R : Type*} [CommRing R]
    (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    (∑ m ∈ Finset.range (Nat.min p q + 1),
      ((((p.choose m) * (q.choose m) * m.factorial : ℕ) : R) *
        ((-1 : R) ^ (p + q - m - 1) * ((p + q - m - 1).factorial : R)))) = 0 := by
  -- The identity is universal in the target commutative ring: prove it over `ℤ` and cast through
  -- the canonical homomorphism `ℤ → R`; the symmetry reduction to the ordered case is isolated in
  -- `partialMatching_mobius_coeff_sum_eq_zero_int`.
  simpa using congrArg ((↑) : ℤ → R) (partialMatching_mobius_coeff_sum_eq_zero_int p q hp hq)

/-- **Vanishing of split cumulants.** If the block weights factor across a nonempty proper cut
`A | univ \ A`, i.e. `f s = f (s ∩ A) * f (s \ A)` for every `s`, then the cumulant transform of
`f` on `univ` vanishes.

Proof: `cumulantTransform_eq_sum_matching` regroups the partitions of `univ` by their
two trace partitions `π` of `A` and `σ` of `univ \ A`; the coefficient of each trace pair is the
partial-matching Möbius sum, which vanishes by `partialMatching_mobius_coeff_sum_eq_zero` because
both trace partitions have at least one block (Speed, "Cumulants and partition lattices",
Austral. J. Statist. 25 (1983), 378--388). -/
lemma cumulantTransform_eq_zero_of_split [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommRing R] (f : Finset ι → R) (A : Finset ι)
    (hA : A.Nonempty) (hAc : (Finset.univ \ A).Nonempty)
    (h_factor : ∀ s, f s = f (s ∩ A) * f (s \ A)) :
    cumulantTransform f Finset.univ = 0 := by
  have hsplit (B : Finset ι) : f B = f (B ∩ A) * f (B ∩ (Finset.univ \ A)) := by
    simpa [Finset.sdiff_eq_inter_compl] using h_factor B
  have hcover : A ∪ (Finset.univ \ A) = Finset.univ :=
    Finset.union_sdiff_of_subset (Finset.subset_univ A)
  have hne : A ∪ (Finset.univ \ A) ≠ ∅ := by
    rw [hcover]; exact Finset.ne_empty_of_mem (Finset.mem_univ hA.choose)
  have hkey := cumulantTransform_eq_sum_matching Finset.disjoint_sdiff hne f hsplit
  rw [hcover] at hkey
  rw [hkey]
  refine Finset.sum_eq_zero fun π _ => Finset.sum_eq_zero fun σ _ => ?_
  rw [partialMatching_mobius_coeff_sum_eq_zero _ _
    (Finset.card_pos.mpr (π.parts_nonempty (Finset.ne_empty_of_mem hA.choose_spec)))
    (Finset.card_pos.mpr (σ.parts_nonempty (Finset.ne_empty_of_mem hAc.choose_spec))), mul_zero]

end Finpartition
