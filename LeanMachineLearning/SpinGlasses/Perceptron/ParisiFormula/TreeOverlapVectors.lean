/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.Order.BigOperators.MonomialBound
import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.CascadePoint
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FiniteFreeEnergy
public import LeanMachineLearning.ForMathlib.Data.Fin.CommonPrefix
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Mul
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.FinTelescope
import LeanMachineLearning.SpinGlasses.Basic

/-!
# Gram vectors for overlaps on a tree

Let `L` be a finite set of leaves of a tree of depth `r`, and let `γ ∧ γ'` be the length of the
common prefix of two leaves. This file represents three kernels as scalar products of vectors that
are indexed by the vertices of the tree. So a standard Gaussian variable at each vertex gives
Gaussian fields with these covariances, and the increments along the levels are independent.

## Main declarations

* `SpinGlasses.weightedTreeVec`: one weight for each level;
  `SpinGlasses.dotProduct_weightedTreeVec_sqrt_sub`: if the squared weights are the increments of a
  monotone function `g`, then the kernel is `g (γ ∧ γ')`.
* `SpinGlasses.treeGramVec`: the kernel `(γ ∧ γ' + 1) / (r + 1)`.
* `SpinGlasses.jointMonomialVec`: the mixed monomial
  `R(σ, σ') ^ p₁ * ((γ ∧ γ' + 1) / (r + 1)) ^ p₂`, with the spin overlap `R`.
* `SpinGlasses.hierarchicalFieldVec`: the kernel `(σ · σ') h(γ ∧ γ')` of the hierarchical magnetic
  field `z(γ) · σ`.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Function Filter Topology
open scoped Matrix NNReal ENNReal

namespace SpinGlasses

variable {r : ℕ} {V : Type*} [DecidableEq V]

/-- Vertex index type for representing the shifted tree overlap `(prefixOverlap α β + 1) / (r + 1)`
and the hierarchical magnetic field on a finite set of leaves `L`: root `none` plus one coordinate
per `(level p, prefix in L)`. -/
abbrev TreeGramIndex (L : Finset (Fin r → V)) : Type _ :=
  Option (Σ p : Fin r, L.image (Fin.take (p.val + 1) p.isLt))

/-- General weighted Gram vector on `TreeGramIndex L` with root weight `w₀` and level-`p` weight
`w p`. Its dot product on `(α, β)` is `w₀² + ∑_{p < prefixOverlap α β} (w p)²`. -/
noncomputable def weightedTreeVec {L : Finset (Fin r → V)} (w₀ : ℝ) (w : Fin r → ℝ)
    (α : L) : TreeGramIndex L → ℝ
  | none => w₀
  | some ⟨p, x⟩ => if Fin.take (p.val + 1) p.isLt α.val = x.val then w p else 0

theorem dotProduct_weightedTreeVec {L : Finset (Fin r → V)} (w₀ : ℝ) (w : Fin r → ℝ)
    (α β : L) :
    weightedTreeVec w₀ w α ⬝ᵥ weightedTreeVec w₀ w β =
      w₀ * w₀ + ∑ p : Fin r,
          if p.val < (Fin.prefixOverlap α.val β.val).val then w p * w p else 0 := by
  rw [dotProduct, Fintype.sum_option, Fintype.sum_sigma]
  simp only [weightedTreeVec]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  let xα : L.image (Fin.take (p.val + 1) p.isLt) :=
    ⟨Fin.take (p.val + 1) p.isLt α.val, Finset.mem_image_of_mem _ α.property⟩
  rw [Finset.sum_eq_single xα]
  · simp only [xα, ↓reduceIte]
    by_cases h : Fin.take (p.val + 1) p.isLt β.val = Fin.take (p.val + 1) p.isLt α.val
    · have hlt : p.val < (Fin.prefixOverlap α.val β.val).val :=
        (Fin.take_eq_take_iff_le_prefixOverlap p.isLt α.val β.val).1 h.symm
      simp [h, hlt]
    · have hnot : ¬ p.val < (Fin.prefixOverlap α.val β.val).val := fun hlt =>
        h ((Fin.take_eq_take_iff_le_prefixOverlap p.isLt α.val β.val).2 hlt).symm
      simp [h, hnot]
  · intro x _ hx
    have hne : Fin.take (p.val + 1) p.isLt α.val ≠ x.val := fun h => hx (Subtype.ext h.symm)
    simp [hne]
  · intro hx; exact absurd (mem_univ xα) hx

/-- **The Gram matrix of the increments of a monotone function on the levels of the tree:** if the
squared weights are the increments of `g`, then the scalar product of two leaves is the value of `g`
at the length of their common prefix. -/
theorem dotProduct_weightedTreeVec_sqrt_sub {L : Finset (Fin r → V)} {g : Fin (r + 1) → ℝ}
    (h0 : 0 ≤ g 0) (hm : Monotone g) (α β : L) :
    weightedTreeVec (√(g 0)) (fun p : Fin r => √(g p.succ - g p.castSucc)) α ⬝ᵥ
        weightedTreeVec (√(g 0)) (fun p : Fin r => √(g p.succ - g p.castSucc)) β =
      g (Fin.prefixOverlap α.val β.val) := by
  have hsq (p : Fin r) : √(g p.succ - g p.castSucc) * √(g p.succ - g p.castSucc) =
      g p.succ - g p.castSucc :=
    Real.mul_self_sqrt (sub_nonneg.2 (hm (Fin.castSucc_lt_succ).le))
  rw [dotProduct_weightedTreeVec, Real.mul_self_sqrt h0]
  simp_rw [hsq, Fin.sum_ite_lt_succ_sub_castSucc]
  ring

/-- Unit Gram vector for the shifted tree overlap `(prefixOverlap α β + 1) / (r + 1)` on a finite
set of leaves `L`. -/
noncomputable def treeGramVec {L : Finset (Fin r → V)} (α : L) : TreeGramIndex L → ℝ :=
  weightedTreeVec (√(r + 1 : ℝ))⁻¹ (fun _ => (√(r + 1 : ℝ))⁻¹) α

theorem dotProduct_treeGramVec {L : Finset (Fin r → V)} (α β : L) :
    treeGramVec α ⬝ᵥ treeGramVec β = ((Fin.prefixOverlap α.val β.val : ℕ) + 1 : ℝ) /
        (r + 1 : ℝ) := by
  have hsq : (√(r + 1 : ℝ))⁻¹ * (√(r + 1 : ℝ))⁻¹ = (r + 1 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  have h := Fin.sum_ite_lt_succ_sub_castSucc (fun j : Fin (r + 1) => ((j : ℕ) + 1 : ℝ) / (r + 1))
    (Fin.prefixOverlap α.val β.val)
  have hd (p : Fin r) : ((p.succ : ℕ) + 1 : ℝ) / (r + 1) - ((p.castSucc : ℕ) + 1 : ℝ) / (r + 1) =
      (r + 1 : ℝ)⁻¹ := by
    rw [← sub_div, Fin.val_succ, Fin.val_castSucc]
    push_cast
    ring
  simp only [hd, Fin.val_zero, Nat.cast_zero, zero_add, one_div] at h
  rw [treeGramVec, treeGramVec, dotProduct_weightedTreeVec]
  rw [hsq, h]
  ring

/-- The shifted tree overlap `(α ∧ β + 1) / (r + 1)` is at most `1` in absolute value, since the
common prefix of two leaves has length at most `r`. -/
theorem abs_prefixOverlap_add_one_div_le_one (α β : Fin r → V) :
    |((Fin.prefixOverlap α β : ℕ) + 1 : ℝ) / (r + 1)| ≤ 1 := by
  rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
  exact_mod_cast Nat.succ_le_succ (Nat.lt_succ_iff.1 (Fin.prefixOverlap α β).isLt)

/-- **Vertex-indexed Gram vectors for mixed monomials `R(σ, σ') ^ p₁ * T(γ, γ') ^ p₂`.**
For `T(γ, γ') = (γ ∧ γ' + 1) / (r + 1)`, the increments of `T ^ p₂` along the tree are
`w₀² = ((0 + 1)/(r + 1)) ^ p₂` at the root `none`, and
`w_q² = ((q + 2)/(r + 1)) ^ p₂ - ((q + 1)/(r + 1)) ^ p₂` at level `q : Fin r`.
Indexing the Gaussian disorder by a single tree vertex `TreeGramIndex L` (as in OpenAI 2026,
Section 5.1) keeps the vertex increments independent across levels, so Bolthausen–Sznitman
invariance applies to the full-tree perturbation. -/
noncomputable def jointMonomialVec {N : ℕ} {L : Finset (Fin r → V)}
    (x : (Fin N → ℤˣ) × L) (p : ℕ × ℕ) :
    (Fin p.1 → Fin N) × TreeGramIndex L → ℝ :=
  fun idx =>
    (∏ i : Fin p.1, (√(N : ℝ))⁻¹ * ((x.1 (idx.1 i) : ℤ) : ℝ)) *
    weightedTreeVec (√(((1 : ℝ) / (r + 1 : ℝ)) ^ p.2))
      (fun q : Fin r =>
        √((((q.val + 2 : ℕ) : ℝ) / (r + 1 : ℝ)) ^ p.2 -
          (((q.val + 1 : ℕ) : ℝ) / (r + 1 : ℝ)) ^ p.2)) x.2 idx.2

/-- The mixed overlap monomial `R(σ, σ') ^ p.1 * T(γ, γ') ^ p.2` of `x = (σ, γ)` and
`y = (σ', γ')`, with the spin overlap `R(σ, σ') = N⁻¹ σ · σ'` and the tree overlap
`T(γ, γ') = (γ ∧ γ' + 1) / (r + 1)`. -/
scoped notation "overlapMonomial[" N ", " r ", " p ", " x ", " y "]" =>
  ((N : ℝ)⁻¹ * (fun i => ((Prod.fst x i : ℤ) : ℝ)) ⬝ᵥ (fun i => ((Prod.fst y i : ℤ) : ℝ))) ^
      Prod.fst p *
    (((Fin.prefixOverlap (Subtype.val (Prod.snd x)) (Subtype.val (Prod.snd y)) : ℕ) + 1 : ℝ) /
      (r + 1 : ℝ)) ^ Prod.snd p

theorem dotProduct_jointMonomialVec {N : ℕ} {L : Finset (Fin r → V)}
    (x y : (Fin N → ℤˣ) × L) (p : ℕ × ℕ) :
    jointMonomialVec x p ⬝ᵥ jointMonomialVec y p = overlapMonomial[N, r, p, x, y] := by
  let g : Fin (r + 1) → ℝ := fun j => (((j.val : ℝ) + 1) / (r + 1 : ℝ)) ^ p.2
  have hg0 : 0 ≤ g 0 := by dsimp [g]; positivity
  have hgm : Monotone g := fun i j hij => by
    dsimp [g]
    gcongr
    exact Fin.le_def.1 hij
  set w : L → TreeGramIndex L → ℝ :=
    weightedTreeVec (√(g 0)) (fun q : Fin r => √(g q.succ - g q.castSucc))
  rw [dotProduct, Fintype.sum_prod_type]
  have hfac : ∀ (a : Fin p.1 → Fin N) (k : TreeGramIndex L),
      jointMonomialVec x p (a, k) * jointMonomialVec y p (a, k) =
        (∏ i : Fin p.1, ((√(N : ℝ))⁻¹ * ((x.1 (a i) : ℤ) : ℝ)) *
            ((√(N : ℝ))⁻¹ * ((y.1 (a i) : ℤ) : ℝ))) *
        (w x.2 k * w y.2 k) := fun a k => by
    simp only [jointMonomialVec, Finset.prod_mul_distrib, w, g, Fin.val_zero, Fin.val_succ,
      Fin.val_castSucc, Nat.cast_zero, zero_add, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    have hq : ∀ q : Fin r, (q.val : ℝ) + 2 = (q.val : ℝ) + 1 + 1 := fun _ => by ring
    simp_rw [hq]
    ring
  simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_mul]
  congr 1
  · rw [← Fintype.prod_sum (fun (_ : Fin p.1) (j : Fin N) =>
        (√(N : ℝ))⁻¹ * ((x.1 j : ℤ) : ℝ) * ((√(N : ℝ))⁻¹ * ((y.1 j : ℤ) : ℝ))),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_mul_mul_comm, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg N)]
  · exact dotProduct_weightedTreeVec_sqrt_sub hg0 hgm x.2 y.2

theorem dotProduct_jointMonomialVec_self {N : ℕ} (hN : N ≠ 0) {L : Finset (Fin r → V)}
    (x : (Fin N → ℤˣ) × L) (p : ℕ × ℕ) :
    jointMonomialVec x p ⬝ᵥ jointMonomialVec x p = 1 := by
  rw [dotProduct_jointMonomialVec, Fin.prefixOverlap_self, Fin.val_last]
  rw [div_self (by positivity : (r + 1 : ℝ) ≠ 0),
    inv_mul_units_dotProduct_self (by simp) (Nat.cast_ne_zero.2 hN) x.1]
  simp only [one_pow, mul_one]

/-- The joint monomials of two configurations have scalar product at most `1` in absolute value:
it is a product of powers of the normalized spin overlap and of `(γ ∧ γ' + 1) / (r + 1)`. -/
theorem abs_dotProduct_jointMonomialVec_le_one {N : ℕ} {L : Finset (Fin r → V)}
    (x y : (Fin N → ℤˣ) × L) (p : ℕ × ℕ) :
    |jointMonomialVec x p ⬝ᵥ jointMonomialVec y p| ≤ 1 := by
  rw [dotProduct_jointMonomialVec]
  exact abs_pow_mul_pow_le_one (abs_inv_mul_units_dotProduct_le_one (by simp) x.1 y.1)
    (abs_prefixOverlap_add_one_div_le_one x.2.val y.2.val) _ _

/-- Coefficient vector for the hierarchical magnetic field `z(γ) · σ` on `(Fin N → ℤˣ) × L` with
field values `0 ≤ h 0 ≤ h 1 ≤ … ≤ h r`. Its Gram matrix is `(σ · σ') * h (γ ∧ γ')`. -/
noncomputable def hierarchicalFieldVec {N : ℕ} {L : Finset (Fin r → V)} (h : Fin (r + 1) → ℝ)
    (x : (Fin N → ℤˣ) × L) : TreeGramIndex L × Fin N → ℝ :=
  fun ⟨k, i⟩ =>
    weightedTreeVec (√(h 0)) (fun p => √(h p.succ - h p.castSucc)) x.2 k * ((x.1 i : ℤ) : ℝ)

theorem dotProduct_hierarchicalFieldVec {N : ℕ} {L : Finset (Fin r → V)}
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    (x y : (Fin N → ℤˣ) × L) :
    hierarchicalFieldVec h x ⬝ᵥ hierarchicalFieldVec h y =
      ((fun i => ((x.1 i : ℤ) : ℝ)) ⬝ᵥ (fun i => ((y.1 i : ℤ) : ℝ))) *
        h (Fin.prefixOverlap x.2.val y.2.val) := by
  set w : L → TreeGramIndex L → ℝ :=
    weightedTreeVec (√(h 0)) (fun p : Fin r => √(h p.succ - h p.castSucc))
  rw [dotProduct, Fintype.sum_prod_type]
  have hfac : ∀ k : TreeGramIndex L,
      ∑ i : Fin N, hierarchicalFieldVec h x (k, i) * hierarchicalFieldVec h y (k, i) =
        (w x.2 k * w y.2 k) *
          ((fun i => ((x.1 i : ℤ) : ℝ)) ⬝ᵥ (fun i => ((y.1 i : ℤ) : ℝ))) := fun k => by
    simp only [hierarchicalFieldVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [w]
    ring
  simp_rw [hfac, ← Finset.sum_mul]
  rw [mul_comm]
  congr 1
  exact dotProduct_weightedTreeVec_sqrt_sub h0 hm x.2 y.2

theorem dotProduct_hierarchicalFieldVec_self {N : ℕ} {L : Finset (Fin r → V)}
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    (x : (Fin N → ℤˣ) × L) :
    hierarchicalFieldVec h x ⬝ᵥ hierarchicalFieldVec h x = N * h (Fin.last r) := by
  rw [dotProduct_hierarchicalFieldVec h0 hm, Fin.prefixOverlap_self]
  rw [dotProduct_units_cast_self, Fintype.card_fin]

end SpinGlasses
